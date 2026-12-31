import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-! Leaf 3: `|P| ≤ 2, k4 ≠ 1, ¬∃ 7-col → ∃ 8-col` of `L_3`. -/

section
open Finset
open scoped Classical
open E19H44Core

namespace E19H44H2R1Leaf3

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

/- Part 1: Universal `n_4 = 7` degree-sequence identity (for `disj_pairs = 0`). -/

private lemma deg4_le4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) : mkD4 L v ≤ 4 := by
  have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
  change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 3 * mkD4 L v +
    2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 at h12
  omega

private lemma deg4_id_nodisj (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (hnodisj : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty) :
    3 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card +
    (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card +
    (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 4 := by
  have hsum1 : ∑ v : Fin 13, mkD4 L v = 28 := by
    have hswap : ∑ v : Fin 13, mkD4 L v = ∑ b ∈ mkL4 L, b.card := by
      calc ∑ v : Fin 13, mkD4 L v
          = ∑ v : Fin 13, ∑ b ∈ mkL4 L, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by
              rw [sum_boole, Nat.cast_id]; simp only [mkD4]; congr 1; ext b; simp [mkL4, mem_filter, and_assoc]
        _ = ∑ b ∈ mkL4 L, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
        _ = ∑ b ∈ mkL4 L, b.card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp
    rw [hswap, sum_congr rfl fun b hb => (mem_filter.mp hb).2, sum_const, smul_eq_mul, hn4]
  have hsum2 : ∑ v : Fin 13, mkD4 L v * (mkD4 L v - 1) = 42 := by
    let P := (mkL4 L ×ˢ mkL4 L).filter fun p => p.1 ≠ p.2
    have hP_card : P.card = 42 := by
      have hdiag : ((mkL4 L ×ˢ mkL4 L).filter fun p => p.1 = p.2).card = 7 := by
        have heq : (mkL4 L ×ˢ mkL4 L).filter (fun p => p.1 = p.2) = (mkL4 L).image (fun a => (a, a)) := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [heq, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hn4]
      have hsp := card_filter_add_card_filter_not (s := mkL4 L ×ˢ mkL4 L) (p := fun p : Block13 × Block13 => p.1 ≠ p.2)
      simp only [not_not] at hsp
      rw [card_product, hn4, hdiag] at hsp
      change P.card + 7 = 7 * 7 at hsp; omega
    have hfib : ∀ p ∈ P, (Finset.univ.filter fun v : Fin 13 => v ∈ p.1 ∧ v ∈ p.2).card = 1 := by
      intro ⟨a, b⟩ hp
      obtain ⟨hab_m, hne⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hab_m
      have heq : (Finset.univ.filter fun v : Fin 13 => v ∈ a ∧ v ∈ b) = a ∩ b := by
        ext v; simp [mem_inter]
      rw [heq]
      have hge1 : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr (hnodisj a ha b hb)
      have hle1 : (a ∩ b).card ≤ 1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
      omega
    have hswap : ∑ v : Fin 13, (P.filter fun p => v ∈ p.1 ∧ v ∈ p.2).card =
        ∑ p ∈ P, (Finset.univ.filter fun v : Fin 13 => v ∈ p.1 ∧ v ∈ p.2).card := by
      simp only [card_filter]
      rw [Finset.sum_comm]
    have hvfib : ∀ v : Fin 13, (P.filter fun p => v ∈ p.1 ∧ v ∈ p.2).card = mkD4 L v * (mkD4 L v - 1) := by
      intro v
      let Bv := L.filter fun b => b.card = 4 ∧ v ∈ b
      have heq : P.filter (fun p => v ∈ p.1 ∧ v ∈ p.2) = (Bv ×ˢ Bv).filter fun p => p.1 ≠ p.2 := by
        ext ⟨a, b⟩; simp only [P, Bv, mkL4, mem_filter, mem_product]
        exact ⟨fun ⟨⟨⟨⟨haL, ha4⟩, ⟨hbL, hb4⟩⟩, hne⟩, hva, hvb⟩ => ⟨⟨⟨haL, ha4, hva⟩, ⟨hbL, hb4, hvb⟩⟩, hne⟩,
               fun ⟨⟨⟨haL, ha4, hva⟩, ⟨hbL, hb4, hvb⟩⟩, hne⟩ => ⟨⟨⟨⟨haL, ha4⟩, ⟨hbL, hb4⟩⟩, hne⟩, hva, hvb⟩⟩
      rw [heq]
      have hdiag : ((Bv ×ˢ Bv).filter fun p => p.1 = p.2).card = Bv.card := by
        have h1 : (Bv ×ˢ Bv).filter (fun p => p.1 = p.2) = Bv.image (fun a => (a, a)) := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [h1, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hsp := card_filter_add_card_filter_not (s := Bv ×ˢ Bv) (p := fun p : Block13 × Block13 => p.1 ≠ p.2)
      simp only [not_not] at hsp
      rw [card_product, hdiag] at hsp
      have hle : Bv.card ≤ Bv.card * Bv.card := Nat.le_mul_self _
      have hmul : Bv.card * (Bv.card - 1) + Bv.card = Bv.card * Bv.card := by
        cases h : Bv.card with | zero => simp | succ m => simp [Nat.mul_succ, Nat.add_comm]
      change ((Bv ×ˢ Bv).filter fun p => p.1 ≠ p.2).card = Bv.card * (Bv.card - 1)
      omega
    have h1 : ∑ v : Fin 13, mkD4 L v * (mkD4 L v - 1) = ∑ p ∈ P, 1 := by
      calc ∑ v : Fin 13, mkD4 L v * (mkD4 L v - 1)
          = ∑ v : Fin 13, (P.filter fun p => v ∈ p.1 ∧ v ∈ p.2).card := sum_congr rfl fun v _ => (hvfib v).symm
        _ = ∑ p ∈ P, (Finset.univ.filter fun v : Fin 13 => v ∈ p.1 ∧ v ∈ p.2).card := hswap
        _ = ∑ p ∈ P, 1 := sum_congr rfl fun p hp => hfib p hp
    rw [h1, sum_const, smul_eq_mul, mul_one, hP_card]
  have hwt : ∀ v : Fin 13,
      (if mkD4 L v = 0 then 6 else if mkD4 L v = 1 then 2 else if mkD4 L v = 4 then 2 else 0) +
      4 * mkD4 L v = mkD4 L v * (mkD4 L v - 1) + 6 := fun v => by
    have h4 := deg4_le4 L hsize hlin hcov hb4 v
    have h0 : mkD4 L v = 0 ∨ mkD4 L v = 1 ∨ mkD4 L v = 2 ∨ mkD4 L v = 3 ∨ mkD4 L v = 4 := by omega
    rcases h0 with h | h | h | h | h <;> simp [h]
  have hsum_wt : (∑ v : Fin 13, (if mkD4 L v = 0 then 6 else if mkD4 L v = 1 then 2 else if mkD4 L v = 4 then 2 else 0)) +
      4 * ∑ v : Fin 13, mkD4 L v = ∑ v : Fin 13, mkD4 L v * (mkD4 L v - 1) + 78 := by
    rw [mul_sum, ← sum_add_distrib]
    have hr : ∑ v : Fin 13, (mkD4 L v * (mkD4 L v - 1) + 6) =
        ∑ v : Fin 13, mkD4 L v * (mkD4 L v - 1) + 78 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]; rfl
    rw [← hr]
    exact sum_congr rfl fun v _ => hwt v
  have hsplit : ∑ v : Fin 13, (if mkD4 L v = 0 then 6 else if mkD4 L v = 1 then 2 else if mkD4 L v = 4 then 2 else 0) =
      6 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card +
      2 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card +
      2 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card := by
    have hpt : ∀ v : Fin 13,
        (if mkD4 L v = 0 then 6 else if mkD4 L v = 1 then 2 else if mkD4 L v = 4 then 2 else 0) =
        (if mkD4 L v = 0 then 6 else 0) + (if mkD4 L v = 1 then 2 else 0) + (if mkD4 L v = 4 then 2 else 0) := fun v => by
      by_cases h0 : mkD4 L v = 0
      · simp [h0]
      · by_cases h1 : mkD4 L v = 1
        · simp [h1]
        · by_cases h4 : mkD4 L v = 4 <;> simp [h0, h1, h4]
    rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, mul_zero, add_zero, smul_eq_mul, mul_comm _ 6, mul_comm _ 2]
  omega

/- Part 2A: Pure Finset `(R, C)`-bicolorability for `|S| ≤ 5`. -/

private def RCBicol {α : Type*} [DecidableEq α] (S : Finset α) (R C : α → α → Prop) : Prop :=
  ∃ b : α → Bool,
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true))

private lemma rc_bicol_of_le5 {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, n ≤ 5 → ∀ (S : Finset α) (R C : α → α → Prop),
      (∀ u v, R u v → R v u) → (∀ u v, C u v → C v u) → S.card = n →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C b c → R c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → C a b → R b c → C c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C a b → R b c → C b c → False) →
      RCBicol S R C := by
  intro n
  induction n with
  | zero =>
    intro _ S _ _ _ _ hcard _ _ _
    have hSe : S = ∅ := card_eq_zero.mp hcard
    subst hSe
    exact ⟨fun _ => false, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
  | succ k ih =>
    intro hk5 S R C hRsym hCsym hcard hRCR hCRC hDP3
    by_cases hRiso : ∃ u ∈ S, ∀ v ∈ S, v ≠ u → ¬ R u v
    · obtain ⟨u, hu, hiso⟩ := hRiso
      obtain ⟨b, hbR, hbC⟩ := ih (by omega) (S.erase u) R C hRsym hCsym (by rw [card_erase_of_mem hu, hcard]; omega)
        (fun a ha b hb c hc => hRCR a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
        (fun a ha b hb c hc => hCRC a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
        (fun a ha b hb c hc => hDP3 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
      refine ⟨fun w => if w = u then false else b w, ?_, ?_⟩
      · intro x hx y hy hxy hRxy
        by_cases hxu : x = u
        · subst hxu; exact absurd hRxy (hiso y hy hxy.symm)
        · by_cases hyu : y = u
          · subst hyu; exact absurd (hRsym _ _ hRxy) (hiso x hx hxu)
          · simp only [if_neg hxu, if_neg hyu]
            exact hbR x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy hRxy
      · intro x hx y hy hxy hCxy
        by_cases hxu : x = u
        · subst hxu; simp
        · by_cases hyu : y = u
          · subst hyu; simp
          · simp only [if_neg hxu, if_neg hyu]
            exact hbC x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy hCxy
    · by_cases hCiso : ∃ u ∈ S, ∀ v ∈ S, v ≠ u → ¬ C u v
      · obtain ⟨u, hu, hiso⟩ := hCiso
        obtain ⟨b, hbR, hbC⟩ := ih (by omega) (S.erase u) R C hRsym hCsym (by rw [card_erase_of_mem hu, hcard]; omega)
          (fun a ha b hb c hc => hRCR a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
          (fun a ha b hb c hc => hCRC a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
          (fun a ha b hb c hc => hDP3 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
        refine ⟨fun w => if w = u then true else b w, ?_, ?_⟩
        · intro x hx y hy hxy hRxy
          by_cases hxu : x = u
          · subst hxu; simp
          · by_cases hyu : y = u
            · subst hyu; simp
            · simp only [if_neg hxu, if_neg hyu]
              exact hbR x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy hRxy
        · intro x hx y hy hxy hCxy
          by_cases hxu : x = u
          · subst hxu; exact absurd hCxy (hiso y hy hxy.symm)
          · by_cases hyu : y = u
            · subst hyu; exact absurd (hCsym _ _ hCxy) (hiso x hx hxu)
            · simp only [if_neg hxu, if_neg hyu]
              exact hbC x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy hCxy
      · have hRnbr : ∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ R u v := fun u hu => by
          by_contra hno; apply hRiso; exact ⟨u, hu, fun v hv hvu h => hno ⟨v, hv, hvu, h⟩⟩
        have hCnbr : ∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ C u v := fun u hu => by
          by_contra hno; apply hCiso; exact ⟨u, hu, fun v hv hvu h => hno ⟨v, hv, hvu, h⟩⟩
        -- Helper: build RCBicol from a C-independent set T_set ⊆ S whose complement S \ T_set is R-independent!
        have hfromT : ∀ Tset : Finset α,
            (∀ x ∈ Tset, ∀ y ∈ Tset, x ≠ y → ¬ C x y) →
            (∀ x ∈ S \ Tset, ∀ y ∈ S \ Tset, x ≠ y → ¬ R x y) → RCBicol S R C := fun Tset hCind hRind =>
          ⟨fun w => decide (w ∈ Tset),
            fun x hx y hy hxy hR ⟨h1, h2⟩ => hRind x (mem_sdiff.mpr ⟨hx, of_decide_eq_false h1⟩)
              y (mem_sdiff.mpr ⟨hy, of_decide_eq_false h2⟩) hxy hR,
            fun x hx y hy hxy hC ⟨h1, h2⟩ => hCind x (of_decide_eq_true h1) y (of_decide_eq_true h2) hxy hC⟩
        have hNR_Cind : ∀ u ∈ S, ∀ x ∈ S.filter (fun v => v ≠ u ∧ R u v),
            ∀ y ∈ S.filter (fun v => v ≠ u ∧ R u v), x ≠ y → ¬ C x y := by
          intro u hu x hx y hy hxy hCxy
          obtain ⟨hxS, hxu, hRux⟩ := mem_filter.mp hx
          obtain ⟨hyS, hyu, hRuy⟩ := mem_filter.mp hy
          exact hRCR u hu x hxS y hyS hxu.symm hyu.symm hxy hRux hCxy (hRsym _ _ hRuy)
        -- Case: exists u with |N_R(u)| >= 2!
        by_cases hex2 : ∃ u ∈ S, 2 ≤ (S.filter fun v => v ≠ u ∧ R u v).card
        · obtain ⟨u, hu, hdu2⟩ := hex2
          let Nu := S.filter fun v => v ≠ u ∧ R u v
          have hdu2' : 2 ≤ Nu.card := hdu2
          have hNu_sub : Nu ⊆ S := filter_subset _ _
          have hu_nNu : u ∉ Nu := fun h => (mem_filter.mp h).2.1 rfl
          have hrem_le2 : ((S \ Nu).erase u).card ≤ 2 := by
            have hsp := card_sdiff_add_card_inter S Nu
            rw [Finset.inter_eq_right.mpr hNu_sub] at hsp
            rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu, hu_nNu⟩)]; omega
          by_cases hremR : ∀ x ∈ S \ Nu, ∀ y ∈ S \ Nu, x ≠ y → ¬ R x y
          · exact hfromT Nu (hNR_Cind u hu) hremR
          · push Not at hremR
            obtain ⟨x, hx_rem, y, hy_rem, hxy, hRxy⟩ := hremR
            obtain ⟨hxS, hxNu⟩ := mem_sdiff.mp hx_rem
            obtain ⟨hyS, hyNu⟩ := mem_sdiff.mp hy_rem
            have hxu : x ≠ u := fun h => by
              subst h; exact hyNu (mem_filter.mpr ⟨hyS, hxy.symm, hRxy⟩)
            have hyu : y ≠ u := fun h => by
              subst h; exact hxNu (mem_filter.mpr ⟨hxS, hxy, hRsym _ _ hRxy⟩)
            have hrem_eq : (S \ Nu).erase u = {x, y} := (eq_of_subset_of_card_le
              (insert_subset (mem_erase.mpr ⟨hxu, hx_rem⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hyu, hy_rem⟩)))
              (by rw [card_pair hxy]; exact hrem_le2)).symm
            have hNu_c2 : Nu.card = 2 := by
              have hsp := card_sdiff_add_card_inter S Nu
              rw [Finset.inter_eq_right.mpr hNu_sub] at hsp
              have h3 : (S \ Nu).card = 3 := by
                have := card_erase_of_mem (mem_sdiff.mpr ⟨hu, hu_nNu⟩)
                rw [hrem_eq, card_pair hxy] at this; omega
              omega
            obtain ⟨v1, v2, hv12, hNu_eq⟩ := Finset.card_eq_two.mp hNu_c2
            have hv1_m : v1 ∈ Nu := hNu_eq ▸ by simp
            have hv2_m : v2 ∈ Nu := hNu_eq ▸ by simp
            obtain ⟨hv1S, hv1u, hRuv1⟩ := mem_filter.mp hv1_m
            obtain ⟨hv2S, hv2u, hRuv2⟩ := mem_filter.mp hv2_m
            have hS_eq : S = {u, v1, v2, x, y} := by
              ext w; constructor
              · intro hw
                by_cases hwn : w ∈ Nu
                · rw [hNu_eq] at hwn; simp only [mem_insert, mem_singleton] at hwn ⊢
                  rcases hwn with rfl | rfl <;> simp
                · by_cases hwu : w = u; simp [hwu]
                  have hwe : w ∈ ({x, y} : Finset α) := hrem_eq ▸ mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hw, hwn⟩⟩
                  simp only [mem_insert, mem_singleton] at hwe ⊢; rcases hwe with rfl | rfl <;> simp
              · intro hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl|rfl|rfl|rfl|rfl <;> assumption
            have htry_add : ∀ p q : α, ({x, y} : Finset α) = {p, q} →
                (∀ v ∈ Nu, ¬ C p v) → RCBicol S R C := fun p q hpq hnoC => by
              have hp_rem : p ∈ (S \ Nu).erase u := hrem_eq.symm ▸ (hpq.symm ▸ by simp)
              have hpu : p ≠ u := (mem_erase.mp hp_rem).1
              have hpNu : p ∉ Nu := (mem_sdiff.mp (mem_erase.mp hp_rem).2).2
              refine hfromT (insert p Nu) ?_ ?_
              · intro a ha b hb hab hCab
                rcases mem_insert.mp ha with rfl | haN <;> rcases mem_insert.mp hb with rfl | hbN
                · exact absurd rfl hab
                · exact hnoC b hbN hCab
                · exact hnoC a haN (hCsym _ _ hCab)
                · exact hNR_Cind u hu a haN b hbN hab hCab
              · intro a ha b hb hab hRab
                obtain ⟨haS, haI⟩ := mem_sdiff.mp ha; obtain ⟨hbS, hbI⟩ := mem_sdiff.mp hb
                have haN : a ∉ Nu := fun h => haI (mem_insert_of_mem h)
                have hbN : b ∉ Nu := fun h => hbI (mem_insert_of_mem h)
                have hap : a ≠ p := fun h => haI (h ▸ mem_insert_self p Nu)
                have hbp : b ≠ p := fun h => hbI (h ▸ mem_insert_self p Nu)
                have ha_uq : a = u ∨ a = q := by
                  by_cases hau : a = u; exact Or.inl hau
                  have ha2 : a ∈ ({p, q} : Finset α) := hpq ▸ hrem_eq ▸ mem_erase.mpr ⟨hau, mem_sdiff.mpr ⟨haS, haN⟩⟩
                  rcases mem_insert.mp ha2 with h | h; exact absurd h hap; exact Or.inr (mem_singleton.mp h)
                have hb_uq : b = u ∨ b = q := by
                  by_cases hbu : b = u; exact Or.inl hbu
                  have hb2 : b ∈ ({p, q} : Finset α) := hpq ▸ hrem_eq ▸ mem_erase.mpr ⟨hbu, mem_sdiff.mpr ⟨hbS, hbN⟩⟩
                  rcases mem_insert.mp hb2 with h | h; exact absurd h hbp; exact Or.inr (mem_singleton.mp h)
                rcases ha_uq with rfl | rfl <;> rcases hb_uq with rfl | rfl
                · exact absurd rfl hab
                · exact hbN (mem_filter.mpr ⟨hbS, hab.symm, hRab⟩)
                · exact haN (mem_filter.mpr ⟨haS, hab, hRsym _ _ hRab⟩)
                · exact absurd rfl hab
            by_cases hxC : ∃ v ∈ Nu, C x v
            · by_cases hyC : ∃ v ∈ Nu, C y v
              · obtain ⟨vx, hvxN, hCx⟩ := hxC
                obtain ⟨vy, hvyN, hCy⟩ := hyC
                have hvxy : vx ≠ vy := fun heq => by
                  subst heq
                  have hvxS := (mem_filter.mp hvxN).1
                  have hxv : x ≠ vx := fun h => hxNu (h ▸ hvxN)
                  have hyv : y ≠ vx := fun h => hyNu (h ▸ hvxN)
                  exact hCRC vx hvxS x hxS y hyS hxv.symm hyv.symm hxy (hCsym _ _ hCx) hRxy hCy
                -- So Nu = {vx, vy}!
                have hNu_vxy : Nu = {vx, vy} := (eq_of_subset_of_card_le
                  (insert_subset hvxN (singleton_subset_iff.mpr hvyN)) (by rw [card_pair hvxy, hNu_c2])).symm
                have hS_vxy : S = {u, vx, vy, x, y} := by
                  rw [hS_eq]; ext w; constructor
                  · intro hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with hw | hw | hw | hw | hw
                    · simp [hw]
                    · have : v1 ∈ ({vx, vy} : Finset α) := hNu_vxy ▸ hv1_m
                      simp only [mem_insert, mem_singleton] at this; rcases this with h | h <;> simp [hw, h]
                    · have : v2 ∈ ({vx, vy} : Finset α) := hNu_vxy ▸ hv2_m
                      simp only [mem_insert, mem_singleton] at this; rcases this with h | h <;> simp [hw, h]
                    · simp [hw]
                    · simp [hw]
                  · intro hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with hw | hw | hw | hw | hw
                    · simp [hw]
                    · have : vx ∈ ({v1, v2} : Finset α) := hNu_eq ▸ hvxN
                      simp only [mem_insert, mem_singleton] at this; rcases this with h | h <;> simp [hw, h]
                    · have : vy ∈ ({v1, v2} : Finset α) := hNu_eq ▸ hvyN
                      simp only [mem_insert, mem_singleton] at this; rcases this with h | h <;> simp [hw, h]
                    · simp [hw]
                    · simp [hw]
                have hvxS : vx ∈ S := (mem_filter.mp hvxN).1
                have hvxu : vx ≠ u := (mem_filter.mp hvxN).2.1
                have hRuvx : R u vx := (mem_filter.mp hvxN).2.2
                have hvyS : vy ∈ S := (mem_filter.mp hvyN).1
                have hvyu : vy ≠ u := (mem_filter.mp hvyN).2.1
                have hRuvy : R u vy := (mem_filter.mp hvyN).2.2
                have hxvx : x ≠ vx := fun h => hxNu (h ▸ hvxN)
                have hxvy : x ≠ vy := fun h => hxNu (h ▸ hvyN)
                have hyvx : y ≠ vx := fun h => hyNu (h ▸ hvxN)
                have hyvy : y ≠ vy := fun h => hyNu (h ▸ hvyN)
                -- u's C-neighbor cannot be x or y (by hCRC), so it must be vx or vy!
                have hnCux : ¬ C u x := fun h => hCRC x hxS u hu vx hvxS hxu hxvx hvxu.symm (hCsym _ _ h) hRuvx (hCsym _ _ hCx)
                have hnCuy : ¬ C u y := fun h => hCRC y hyS u hu vy hvyS hyu hyvy hvyu.symm (hCsym _ _ h) hRuvy (hCsym _ _ hCy)
                have hCu_in : C u vx ∨ C u vy := by
                  obtain ⟨w, hwS, hwu, hCuw⟩ := hCnbr u hu
                  rw [hS_vxy] at hwS; simp only [mem_insert, mem_singleton] at hwS
                  rcases hwS with rfl | rfl | rfl | rfl | rfl
                  · exact absurd rfl hwu
                  · exact Or.inl hCuw
                  · exact Or.inr hCuw
                  · exact absurd hCuw hnCux
                  · exact absurd hCuw hnCuy
                have hnCuv_both : ¬ (C u vx ∧ C u vy) := fun ⟨h1, h2⟩ =>
                  hDP3 vx hvxS u hu vy hvyS hvxu hvxy hvyu.symm (hRsym _ _ hRuvx) (hCsym _ _ h1) hRuvy h2
                -- WLOG helper for C u vA, C a vA, C b vB, R u vA, R u vB, R a b: T = {u, a, vB}, F = {vA, b}!
                have hsolve_sym : ∀ vA vB a b : α,
                    S = {u, vA, vB, a, b} → vA ∈ S → vB ∈ S → a ∈ S → b ∈ S →
                    vA ≠ u → vB ≠ u → vA ≠ vB → a ≠ u → b ≠ u → a ≠ b →
                    a ≠ vA → a ≠ vB → b ≠ vA → b ≠ vB →
                    R u vA → R u vB → R a b → C a vA → C b vB →
                    C u vA → ¬ C u vB → ¬ C u a → RCBicol S R C := by
                  intro vA vB a b hS5 hvAS hvBS haS hbS hvAu hvBu hvAB hau hbu hab havA havB hbvA hbvB
                    hRuA hRuB hRab hCaA hCbB hCuA hnCuB hnCua
                  have hnCaB : ¬ C a vB := fun h => hCRC vB hvBS a haS b hbS havB.symm hbvB.symm hab (hCsym _ _ h) hRab hCbB
                  have hnR_Ab : ¬ R vA b := fun h => hRCR b hbS vA hvAS a haS hbvA hab.symm havA.symm (hRsym _ _ h) (hCsym _ _ hCaA) hRab
                  refine hfromT {u, a, vB} ?_ ?_
                  · intro p hp q hq hpq hCpq
                    simp only [mem_insert, mem_singleton] at hp hq
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                    · exact absurd rfl hpq
                    · exact hnCua hCpq
                    · exact hnCuB hCpq
                    · exact hnCua (hCsym _ _ hCpq)
                    · exact absurd rfl hpq
                    · exact hnCaB hCpq
                    · exact hnCuB (hCsym _ _ hCpq)
                    · exact hnCaB (hCsym _ _ hCpq)
                    · exact absurd rfl hpq
                  · intro p hp q hq hpq hRpq
                    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp; obtain ⟨hqS, hqT⟩ := mem_sdiff.mp hq
                    rw [hS5] at hpS hqS; simp only [mem_insert, mem_singleton] at hpS hqS hpT hqT
                    rcases hpS with rfl|rfl|rfl|rfl|rfl <;> try (exfalso; apply hpT; simp)
                    · rcases hqS with rfl|rfl|rfl|rfl|rfl <;> try (exfalso; apply hqT; simp)
                      · exact absurd rfl hpq
                      · exact hnR_Ab hRpq
                    · rcases hqS with rfl|rfl|rfl|rfl|rfl <;> try (exfalso; apply hqT; simp)
                      · exact hnR_Ab (hRsym _ _ hRpq)
                      · exact absurd rfl hpq
                rcases hCu_in with hCu1 | hCu2
                · exact hsolve_sym vx vy x y hS_vxy hvxS hvyS hxS hyS hvxu hvyu hvxy hxu hyu hxy
                    hxvx hxvy hyvx hyvy hRuvx hRuvy hRxy hCx hCy hCu1 (fun h => hnCuv_both ⟨hCu1, h⟩) hnCux
                · exact hsolve_sym vy vx y x (by rw [hS_vxy]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩)
                    hvyS hvxS hyS hxS hvyu hvxu hvxy.symm hyu hxu hxy.symm
                    hyvy hyvx hxvy hxvx hRuvy hRuvx (hRsym _ _ hRxy) hCy hCx hCu2 (fun h => hnCuv_both ⟨h, hCu2⟩) hnCuy
              · push Not at hyC
                exact htry_add y x (Finset.pair_comm x y) hyC
            · push Not at hxC
              exact htry_add x y rfl hxC
        · -- Every u ∈ S has |N_R(u)| = 1 (a matching)!
          have hdeg1 : ∀ u ∈ S, (S.filter fun v => v ≠ u ∧ R u v).card = 1 := fun u hu => by
            have hle1 : (S.filter fun v => v ≠ u ∧ R u v).card ≤ 1 := by
              by_contra hgt; exact hex2 ⟨u, hu, by omega⟩
            obtain ⟨v, hvS, hvu, hRuv⟩ := hRnbr u hu
            have hge1 : 1 ≤ (S.filter fun v => v ≠ u ∧ R u v).card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvS, hvu, hRuv⟩⟩
            omega
          have huniqR : ∀ u ∈ S, ∀ v1 ∈ S, ∀ v2 ∈ S, v1 ≠ u → v2 ≠ u → R u v1 → R u v2 → v1 = v2 := by
            intro u hu v1 hv1 v2 hv2 h1u h2u hR1 hR2
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg1 u hu)
            have h1m : v1 ∈ ({w} : Finset α) := hw ▸ mem_filter.mpr ⟨hv1, h1u, hR1⟩
            have h2m : v2 ∈ ({w} : Finset α) := hw ▸ mem_filter.mpr ⟨hv2, h2u, hR2⟩
            exact (mem_singleton.mp h1m).trans (mem_singleton.mp h2m).symm
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          obtain ⟨b, hb, hba, hRab⟩ := hRnbr a ha
          have h2le : 2 ≤ S.card := by
            have := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
            rw [card_pair hba.symm] at this; exact this
          have hrem_c : ((S.erase a).erase b).card = S.card - 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hba, hb⟩), card_erase_of_mem ha]; omega
          by_cases h2 : S.card = 2
          · have hSab : S = {a, b} := (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [card_pair hba.symm, h2])).symm
            refine hfromT {b} (fun x hx y hy hxy _ => absurd ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) hxy) ?_
            intro x hx y hy hxy _
            obtain ⟨hxS, hxb⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyb⟩ := mem_sdiff.mp hy
            rw [hSab] at hxS hyS; simp only [mem_insert, mem_singleton] at hxS hyS hxb hyb
            rcases hxS with rfl | rfl; · rcases hyS with rfl | rfl; exact absurd rfl hxy; exact absurd rfl hyb
            · exact absurd rfl hxb
          · have hrem_pos : 0 < ((S.erase a).erase b).card := by omega
            obtain ⟨c, hc_er⟩ := Finset.card_pos.mp hrem_pos
            have hcb : c ≠ b := (mem_erase.mp hc_er).1
            have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc_er).2).1
            have hcS : c ∈ S := (mem_erase.mp (mem_erase.mp hc_er).2).2
            obtain ⟨d, hdS, hdc, hRcd⟩ := hRnbr c hcS
            have hda : d ≠ a := fun h => hcb (huniqR a ha c hcS b hb hca hba (hRsym _ _ (h ▸ hRcd)) hRab)
            have hdb : d ≠ b := fun h => hca (huniqR b hb c hcS a ha hcb hba.symm (hRsym _ _ (h ▸ hRcd)) (hRsym _ _ hRab))
            have h4le : 4 ≤ S.card := by
              have hsub : ({a, b, c, d} : Finset α) ⊆ S := insert_subset ha (insert_subset hb (insert_subset hcS (singleton_subset_iff.mpr hdS)))
              have hc4 : ({a, b, c, d} : Finset α).card = 4 := by
                rw [card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
                  card_insert_of_notMem (by simp [hcb.symm, hdb.symm]), card_pair hdc.symm]
              exact hc4 ▸ card_le_card hsub
            by_cases h5 : S.card = 5
            · exfalso
              have hrem1 : (S \ {a, b, c, d}).card = 1 := by
                have hsub : ({a, b, c, d} : Finset α) ⊆ S := insert_subset ha (insert_subset hb (insert_subset hcS (singleton_subset_iff.mpr hdS)))
                have hc4 : ({a, b, c, d} : Finset α).card = 4 := by
                  rw [card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
                    card_insert_of_notMem (by simp [hcb.symm, hdb.symm]), card_pair hdc.symm]
                have hsp := card_sdiff_add_card_inter S {a, b, c, d}
                rw [Finset.inter_eq_right.mpr hsub, hc4, h5] at hsp; omega
              obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hrem1
              have he_m := he_eq.symm ▸ mem_singleton_self e
              obtain ⟨heS, hen⟩ := mem_sdiff.mp he_m
              simp only [mem_insert, mem_singleton, not_or] at hen
              obtain ⟨hea, heb, hec, hed⟩ := hen
              obtain ⟨w, hwS, hwe, hRew⟩ := hRnbr e heS
              have hS5 : S = {a, b, c, d, e} := by
                ext z; constructor
                · intro hz
                  by_cases h4' : z ∈ ({a, b, c, d} : Finset α)
                  · simp only [mem_insert, mem_singleton] at h4' ⊢; rcases h4' with rfl|rfl|rfl|rfl <;> simp
                  · have hze : z = e := mem_singleton.mp (he_eq ▸ mem_sdiff.mpr ⟨hz, h4'⟩)
                    simp [hze]
                · intro hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
              rw [hS5] at hwS; simp only [mem_insert, mem_singleton] at hwS
              rcases hwS with hwS | hwS | hwS | hwS | hwS <;> rw [hwS] at hwe hRew
              · exact heb (huniqR a ha e heS b hb hea hba (hRsym _ _ hRew) hRab)
              · exact hea (huniqR b hb e heS a ha heb hba.symm (hRsym _ _ hRew) (hRsym _ _ hRab))
              · exact hed (huniqR c hcS e heS d hdS hec hdc (hRsym _ _ hRew) hRcd)
              · exact hec (huniqR d hdS e heS c hcS hed hdc.symm (hRsym _ _ hRew) (hRsym _ _ hRcd))
              · exact absurd rfl hwe
            · have hS4 : S = {a, b, c, d} := (eq_of_subset_of_card_le
                (insert_subset ha (insert_subset hb (insert_subset hcS (singleton_subset_iff.mpr hdS))))
                (by rw [card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
                      card_insert_of_notMem (by simp [hcb.symm, hdb.symm]), card_pair hdc.symm]; omega)).symm
              have htry_pair : ∀ x y p q : α, S = {x, y, p, q} → ¬ C x y → ¬ R p q → RCBicol S R C := by
                intro x y p q hS' hnCxy hnRpq
                refine hfromT {x, y} ?_ ?_
                · intro u hu v hv huv hCuv
                  simp only [mem_insert, mem_singleton] at hu hv
                  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                  · exact absurd rfl huv
                  · exact hnCxy hCuv
                  · exact hnCxy (hCsym _ _ hCuv)
                  · exact absurd rfl huv
                · intro u hu v hv huv hRuv
                  obtain ⟨huS, huT⟩ := mem_sdiff.mp hu; obtain ⟨hvS, hvT⟩ := mem_sdiff.mp hv
                  rw [hS'] at huS hvS; simp only [mem_insert, mem_singleton] at huS hvS huT hvT
                  rcases huS with huS|huS|huS|huS <;> rw [huS] at huT huv hRuv <;> try (exfalso; apply huT; simp)
                  · rcases hvS with hvS|hvS|hvS|hvS <;> rw [hvS] at hvT huv hRuv <;> try (exfalso; apply hvT; simp)
                    · exact absurd rfl huv
                    · exact hnRpq hRuv
                  · rcases hvS with hvS|hvS|hvS|hvS <;> rw [hvS] at hvT huv hRuv <;> try (exfalso; apply hvT; simp)
                    · exact hnRpq (hRsym _ _ hRuv)
                    · exact absurd rfl huv
              have hnRac : ¬ R a c := fun h => hcb (huniqR a ha c hcS b hb hca hba h hRab)
              have hnRad : ¬ R a d := fun h => hdb (huniqR a ha d hdS b hb hda hba h hRab)
              have hnRbc : ¬ R b c := fun h => hca (huniqR b hb c hcS a ha hcb hba.symm h (hRsym _ _ hRab))
              have hnRbd : ¬ R b d := fun h => hda (huniqR b hb d hdS a ha hdb hba.symm h (hRsym _ _ hRab))
              by_cases hCbd : C b d
              · by_cases hCbc : C b c
                · exact absurd (hCRC b hb c hcS d hdS hcb.symm hdb.symm hdc.symm hCbc hRcd (hCsym _ _ hCbd)) id
                · exact htry_pair b c a d (by rw [hS4]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)) hCbc hnRad
              · exact htry_pair b d a c (by rw [hS4]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)) hCbd hnRac

/- Corollary: `|S| ≤ 4`, one vertex `t1 ∈ S` forced to `false` (no other vertex shares its C-color, or we just forbid `b t1 = true`). -/
private lemma rc_bicol_forced_false {α : Type*} [DecidableEq α]
    (S : Finset α) (R C : α → α → Prop)
    (hRsym : ∀ u v, R u v → R v u) (hCsym : ∀ u v, C u v → C v u)
    (hcard : S.card ≤ 4) (t1 : α) (ht1 : t1 ∈ S)
    (hRCR : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C b c → R c a → False)
    (hCRC : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → C a b → R b c → C c a → False)
    (hDP3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C a b → R b c → C b c → False) :
    ∃ b : α → Bool, b t1 = false ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true)) := by
  let Nt := S.filter fun v => v ≠ t1 ∧ R t1 v
  have hNt_sub : Nt ⊆ S := filter_subset _ _
  have ht1_nNt : t1 ∉ Nt := fun h => (mem_filter.mp h).2.1 rfl
  have hNt_Cind : ∀ x ∈ Nt, ∀ y ∈ Nt, x ≠ y → ¬ C x y := by
    intro x hx y hy hxy hCxy
    obtain ⟨hxS, hxt, hRx⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyt, hRy⟩ := mem_filter.mp hy
    exact hRCR t1 ht1 x hxS y hyS hxt.symm hyt.symm hxy hRx hCxy (hRsym _ _ hRy)
  have hfromT : ∀ Tset : Finset α, t1 ∉ Tset →
      (∀ x ∈ Tset, ∀ y ∈ Tset, x ≠ y → ¬ C x y) →
      (∀ x ∈ S \ Tset, ∀ y ∈ S \ Tset, x ≠ y → ¬ R x y) →
      ∃ b : α → Bool, b t1 = false ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true)) := fun Tset ht1n hCind hRind =>
    ⟨fun w => decide (w ∈ Tset), decide_eq_false ht1n,
      fun x hx y hy hxy hR ⟨h1, h2⟩ => hRind x (mem_sdiff.mpr ⟨hx, of_decide_eq_false h1⟩)
        y (mem_sdiff.mpr ⟨hy, of_decide_eq_false h2⟩) hxy hR,
      fun x hx y hy hxy hC ⟨h1, h2⟩ => hCind x (of_decide_eq_true h1) y (of_decide_eq_true h2) hxy hC⟩
  by_cases hNt0 : Nt = ∅
  · obtain ⟨b, hbR, hbC⟩ := rc_bicol_of_le5 (S.erase t1).card
      (by rw [card_erase_of_mem ht1]; omega) (S.erase t1) R C hRsym hCsym rfl
      (fun a ha b hb c hc => hRCR a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
      (fun a ha b hb c hc => hCRC a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
      (fun a ha b hb c hc => hDP3 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
    refine ⟨fun w => if w = t1 then false else b w, if_pos rfl, ?_, ?_⟩
    · intro x hx y hy hxy hRxy
      by_cases hxt : x = t1
      · subst hxt; exfalso; exact notMem_empty y (hNt0 ▸ mem_filter.mpr ⟨hy, hxy.symm, hRxy⟩)
      · by_cases hyt : y = t1
        · subst hyt; exfalso; exact notMem_empty x (hNt0 ▸ mem_filter.mpr ⟨hx, hxt, hRsym _ _ hRxy⟩)
        · simp only [if_neg hxt, if_neg hyt]
          exact hbR x (mem_erase.mpr ⟨hxt, hx⟩) y (mem_erase.mpr ⟨hyt, hy⟩) hxy hRxy
    · intro x hx y hy hxy hCxy
      by_cases hxt : x = t1
      · subst hxt; simp
      · by_cases hyt : y = t1
        · subst hyt; simp
        · simp only [if_neg hxt, if_neg hyt]
          exact hbC x (mem_erase.mpr ⟨hxt, hx⟩) y (mem_erase.mpr ⟨hyt, hy⟩) hxy hCxy
  · have hNt_ge1 : 1 ≤ Nt.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNt0)
    by_cases hremR : ∀ x ∈ S \ Nt, ∀ y ∈ S \ Nt, x ≠ y → ¬ R x y
    · exact hfromT Nt ht1_nNt hNt_Cind hremR
    · push Not at hremR
      obtain ⟨x, hx_rem, y, hy_rem, hxy, hRxy⟩ := hremR
      obtain ⟨hxS, hxNt⟩ := mem_sdiff.mp hx_rem
      obtain ⟨hyS, hyNt⟩ := mem_sdiff.mp hy_rem
      have hxt : x ≠ t1 := fun h => hyNt (mem_filter.mpr ⟨hyS, h ▸ hxy.symm, h ▸ hRxy⟩)
      have hyt : y ≠ t1 := fun h => hxNt (mem_filter.mpr ⟨hxS, h ▸ hxy, hRsym _ _ (h ▸ hRxy)⟩)
      have hNt_c1 : Nt.card = 1 := by
        have h3 : 3 ≤ (S \ Nt).card := by
          have hsub : ({t1, x, y} : Finset α) ⊆ S \ Nt :=
            insert_subset (mem_sdiff.mpr ⟨ht1, ht1_nNt⟩) (insert_subset hx_rem (singleton_subset_iff.mpr hy_rem))
          have hc3 : ({t1, x, y} : Finset α).card = 3 := by
            rw [card_insert_of_notMem (by simp [hxt.symm, hyt.symm]), card_pair hxy]
          exact hc3 ▸ card_le_card hsub
        have hsp := card_sdiff_add_card_inter S Nt
        rw [Finset.inter_eq_right.mpr hNt_sub] at hsp; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hNt_c1
      have hzNt : z ∈ Nt := hz_eq.symm ▸ mem_singleton_self z
      obtain ⟨hzS, hzt, hRtz⟩ := mem_filter.mp hzNt
      have hS_eq : S = {t1, z, x, y} := by
        have hsub : ({t1, z, x, y} : Finset α) ⊆ S :=
          insert_subset ht1 (insert_subset hzS (insert_subset hxS (singleton_subset_iff.mpr hyS)))
        have hxz : x ≠ z := fun h => hxNt (h ▸ hzNt)
        have hyz : y ≠ z := fun h => hyNt (h ▸ hzNt)
        have hc4 : ({t1, z, x, y} : Finset α).card = 4 := by
          rw [card_insert_of_notMem (by simp [hzt.symm, hxt.symm, hyt.symm]),
            card_insert_of_notMem (by simp [hxz.symm, hyz.symm]), card_pair hxy]
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      have htry_z : ∀ p q : α, S = {t1, z, p, q} → p ≠ t1 → q ≠ t1 → p ≠ z → q ≠ z →
          ¬ C z p → ¬ R t1 q →
          ∃ b : α → Bool, b t1 = false ∧
            (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
            (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true)) := by
        intro p q hS' hpt hqt hpz hqz hnCzp hnRtq
        refine hfromT {z, p} (by simp [hzt.symm, hpt.symm]) ?_ ?_
        · intro a ha b hb hab hCab
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hnCzp hCab
          · exact hnCzp (hCsym _ _ hCab)
          · exact absurd rfl hab
        · intro a ha b hb hab hRab
          obtain ⟨haS, haT⟩ := mem_sdiff.mp ha; obtain ⟨hbS, hbT⟩ := mem_sdiff.mp hb
          rw [hS'] at haS hbS; simp only [mem_insert, mem_singleton] at haS hbS haT hbT
          rcases haS with haS|haS|haS|haS <;> rw [haS] at haT hab hRab <;> try (exfalso; apply haT; simp)
          · rcases hbS with hbS|hbS|hbS|hbS <;> rw [hbS] at hbT hab hRab <;> try (exfalso; apply hbT; simp)
            · exact absurd rfl hab
            · exact hnRtq hRab
          · rcases hbS with hbS|hbS|hbS|hbS <;> rw [hbS] at hbT hab hRab <;> try (exfalso; apply hbT; simp)
            · exact hnRtq (hRsym _ _ hRab)
            · exact absurd rfl hab
      have hnRtx : ¬ R t1 x := fun h => hxNt (mem_filter.mpr ⟨hxS, hxt, h⟩)
      have hnRty : ¬ R t1 y := fun h => hyNt (mem_filter.mpr ⟨hyS, hyt, h⟩)
      have hxz : x ≠ z := fun h => hxNt (h ▸ hzNt)
      have hyz : y ≠ z := fun h => hyNt (h ▸ hzNt)
      by_cases hCzx : C z x
      · by_cases hCzy : C z y
        · exact absurd (hCRC z hzS x hxS y hyS hxz.symm hyz.symm hxy hCzx hRxy (hCsym _ _ hCzy)) id
        · exact htry_z y x (by rw [hS_eq]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)) hyt hxt hyz hxz hCzy hnRtx
      · exact htry_z x y hS_eq hxt hyt hxz hyz hCzx hnRty

/- Part 2B: Pure Finset 2-free (`{6, 7}` + extra `av ⊆ Fin 6`) list coloring for `|S| ≤ 5`. -/

private def TwoFreeCol {α : Type*} [DecidableEq α] (S : Finset α) (adj : α → α → Prop)
    (av : α → Finset (Fin 6)) : Prop :=
  ∃ col : α → Fin 8,
    (∀ u ∈ S, col u = 6 ∨ col u = 7 ∨ ∃ c ∈ av u, col u = ⟨c.1, by omega⟩) ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v → col u ≠ col v)

private lemma twofree_bipartite {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6))
    (A : Finset α)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ adj u v)
    (hB : ∀ u ∈ S \ A, ∀ v ∈ S \ A, u ≠ v → ¬ adj u v) :
    TwoFreeCol S adj av := by
  refine ⟨fun u => if u ∈ A then 6 else 7, fun u _ => by dsimp only; split_ifs; exact Or.inl rfl; exact Or.inr (Or.inl rfl), ?_⟩
  intro u hu v hv huv hadj
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exact absurd hadj (hA u huA v hvA huv)
  · simp [huA, hvA]
  · simp [huA, hvA]
  · exact absurd hadj (hB u (mem_sdiff.mpr ⟨hu, huA⟩) v (mem_sdiff.mpr ⟨hv, hvA⟩) huv)

private lemma twofree_tri_free_le4 {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, n ≤ 4 → ∀ (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6)),
      (∀ u v, adj u v → adj v u) → S.card = n →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → adj a b → adj a c → adj b c → False) →
      TwoFreeCol S adj av := by
  intro n
  induction n with
  | zero =>
    intro _ S adj av _ hcard _
    have hSe : S = ∅ := card_eq_zero.mp hcard; subst hSe
    exact ⟨fun _ => 6, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
  | succ k ih =>
    intro hk4 S adj av hsym hcard hnoK3
    by_cases hex1 : ∃ u ∈ S, (S.filter fun v => v ≠ u ∧ adj u v).card ≤ 1
    · obtain ⟨u, hu, hdu1⟩ := hex1
      obtain ⟨col, hcol_ok, hcol_adj⟩ := ih (by omega) (S.erase u) adj av hsym (by rw [card_erase_of_mem hu, hcard]; omega)
        (fun a ha b hb c hc => hnoK3 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
      let Nu := S.filter fun v => v ≠ u ∧ adj u v
      have hcu : ∃ c : Fin 8, (c = 6 ∨ c = 7) ∧ ∀ v ∈ Nu, col v ≠ c := by
        by_cases h0 : Nu = ∅
        · exact ⟨6, Or.inl rfl, fun v hv => absurd hv (h0 ▸ notMem_empty v)⟩
        · have hc1 : Nu.card = 1 := by
            change Nu.card ≤ 1 at hdu1
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
          by_cases h6 : col w = 6
          · exact ⟨7, Or.inr rfl, fun v hv => by have hvw : v = w := mem_singleton.mp (hw ▸ hv); rw [hvw, h6]; decide⟩
          · exact ⟨6, Or.inl rfl, fun v hv => by have hvw : v = w := mem_singleton.mp (hw ▸ hv); rw [hvw]; exact h6⟩
      obtain ⟨c, hc67, hc_ok⟩ := hcu
      refine ⟨fun w => if w = u then c else col w, ?_, ?_⟩
      · intro w hw
        by_cases hwu : w = u
        · subst hwu; simp only; rcases hc67 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · simp only [if_neg hwu]; exact hcol_ok w (mem_erase.mpr ⟨hwu, hw⟩)
      · intro x hx y hy hxy hadj
        by_cases hxu : x = u
        · subst hxu; simp only [if_neg hxy.symm]
          exact (hc_ok y (mem_filter.mpr ⟨hy, hxy.symm, hadj⟩)).symm
        · by_cases hyu : y = u
          · subst hyu; simp only [if_neg hxu]
            exact hc_ok x (mem_filter.mpr ⟨hx, hxu, hsym _ _ hadj⟩)
          · simp only [if_neg hxu, if_neg hyu]
            exact hcol_adj x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy hadj
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let Nu := S.filter fun v => v ≠ u ∧ adj u v
      have hdu2 : 2 ≤ Nu.card := by by_contra h; exact hex1 ⟨u, hu, by change Nu.card ≤ 1; omega⟩
      refine twofree_bipartite S adj av Nu ?_ ?_
      · intro x hx y hy hxy hadj
        obtain ⟨hxS, hxu, hux⟩ := mem_filter.mp hx
        obtain ⟨hyS, hyu, huy⟩ := mem_filter.mp hy
        exact hnoK3 u hu x hxS y hyS hxu.symm hyu.symm hxy hux huy hadj
      · intro x hx y hy hxy hadj
        obtain ⟨hxS, hxN⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyN⟩ := mem_sdiff.mp hy
        have hrem2 : (S \ Nu).card ≤ 2 := by
          have hsp := card_sdiff_add_card_inter S Nu
          rw [Finset.inter_eq_right.mpr (filter_subset _ _)] at hsp
          change (S \ Nu).card + Nu.card = S.card at hsp; omega
        have hu_rem : u ∈ S \ Nu := mem_sdiff.mpr ⟨hu, fun h => (mem_filter.mp h).2.1 rfl⟩
        have hxu_or : x = u ∨ y = u := by
          by_contra hno; push Not at hno
          have h3 : 3 ≤ (S \ Nu).card := by
            have hsub : ({u, x, y} : Finset α) ⊆ S \ Nu := insert_subset hu_rem (insert_subset hx (singleton_subset_iff.mpr hy))
            have hc3 : ({u, x, y} : Finset α).card = 3 := by
              rw [card_insert_of_notMem (by simp [hno.1.symm, hno.2.symm]), card_pair hxy]
            exact hc3 ▸ card_le_card hsub
          omega
        rcases hxu_or with rfl | rfl
        · exact hyN (mem_filter.mpr ⟨hyS, hxy.symm, hadj⟩)
        · exact hxN (mem_filter.mpr ⟨hxS, hxy, hsym _ _ hadj⟩)

private lemma twofree_add_one {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6))
    (x : α) (hx : x ∈ S) (c : Fin 6) (hc : c ∈ av x)
    (hcol : ∃ col : α → Fin 8,
      (∀ u ∈ S.erase x, col u = 6 ∨ col u = 7) ∧
      (∀ u ∈ S.erase x, ∀ v ∈ S.erase x, u ≠ v → adj u v → col u ≠ col v)) :
    TwoFreeCol S adj av := by
  obtain ⟨col, h67, hadj⟩ := hcol
  refine ⟨fun u => if u = x then ⟨c.1, by omega⟩ else col u, ?_, ?_⟩
  · intro u hu
    dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl]; exact Or.inr (Or.inr ⟨c, hc, rfl⟩)
    · rw [if_neg hux]; rcases h67 u (mem_erase.mpr ⟨hux, hu⟩) with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  · intro u hu v hv huv h
    dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl, if_neg huv.symm]
      rcases h67 v (mem_erase.mpr ⟨huv.symm, hv⟩) with hv6 | hv6 <;> (rw [hv6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
    · by_cases hvx : v = x
      · subst hvx; rw [if_neg hux, if_pos rfl]
        rcases h67 u (mem_erase.mpr ⟨hux, hu⟩) with hu6 | hu6 <;> (rw [hu6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
      · rw [if_neg hux, if_neg hvx]; exact hadj u (mem_erase.mpr ⟨hux, hu⟩) v (mem_erase.mpr ⟨hvx, hv⟩) huv h

private lemma twofree_add_one_tri_free {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6))
    (hsym : ∀ u v, adj u v → adj v u) (hle5 : S.card ≤ 5)
    (x : α) (hx : x ∈ S) (c : Fin 6) (hc : c ∈ av x)
    (hnoK3 : ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, ∀ d ∈ S.erase x,
      a ≠ b → a ≠ d → b ≠ d → adj a b → adj a d → adj b d → False) :
    TwoFreeCol S adj av := by
  obtain ⟨col, hok, hadj⟩ := twofree_tri_free_le4 (S.erase x).card (by rw [card_erase_of_mem hx]; omega)
    (S.erase x) adj (fun _ => ∅) hsym rfl hnoK3
  refine twofree_add_one S adj av x hx c hc ⟨col, fun u hu => ?_, hadj⟩
  rcases hok u hu with h | h | ⟨c', hc', _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hc' (notMem_empty _)

private lemma twofree_add_two_tri_free {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6))
    (hsym : ∀ u v, adj u v → adj v u) (hle5 : S.card ≤ 5)
    (x y : α) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (cx cy : Fin 6) (hcx : cx ∈ av x) (hcy : cy ∈ av y)
    (hcompat : ¬ adj x y ∨ cx ≠ cy)
    (hnoK3 : ∀ a ∈ (S.erase x).erase y, ∀ b ∈ (S.erase x).erase y, ∀ d ∈ (S.erase x).erase y,
      a ≠ b → a ≠ d → b ≠ d → adj a b → adj a d → adj b d → False) :
    TwoFreeCol S adj av := by
  let R := (S.erase x).erase y
  obtain ⟨col, hok, hadj⟩ := twofree_tri_free_le4 R.card
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx]; omega)
    R adj (fun _ => ∅) hsym rfl hnoK3
  have h67 : ∀ u ∈ R, col u = 6 ∨ col u = 7 := fun u hu => by
    rcases hok u hu with h | h | ⟨c', hc', _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hc' (notMem_empty _)
  refine ⟨fun u => if u = x then ⟨cx.1, by omega⟩ else if u = y then ⟨cy.1, by omega⟩ else col u, ?_, ?_⟩
  · intro u hu
    dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl]; exact Or.inr (Or.inr ⟨cx, hcx, rfl⟩)
    · by_cases huy : u = y
      · subst huy; rw [if_neg hux, if_pos rfl]; exact Or.inr (Or.inr ⟨cy, hcy, rfl⟩)
      · rw [if_neg hux, if_neg huy]
        rcases h67 u (mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · intro u hu v hv huv h
    dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl, if_neg huv.symm]
      by_cases hvy : v = y
      · subst hvy; rw [if_pos rfl]
        rcases hcompat with hna | hne
        · exact absurd h hna
        · intro heq; exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
      · rw [if_neg hvy]
        rcases h67 v (mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨huv.symm, hv⟩⟩) with hv6 | hv6 <;>
          (rw [hv6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
    · by_cases huy : u = y
      · subst huy; rw [if_neg hux, if_pos rfl]
        by_cases hvx : v = x
        · subst hvx; rw [if_pos rfl]
          rcases hcompat with hna | hne
          · exact absurd (hsym _ _ h) hna
          · intro heq; exact hne.symm (Fin.ext (by simpa using congrArg Fin.val heq))
        · rw [if_neg hvx, if_neg huv.symm]
          rcases h67 v (mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨hvx, hv⟩⟩) with hv6 | hv6 <;>
            (rw [hv6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
      · rw [if_neg hux, if_neg huy]
        by_cases hvx : v = x
        · subst hvx; rw [if_pos rfl]
          rcases h67 u (mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩) with hu6 | hu6 <;>
            (rw [hu6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
        · by_cases hvy : v = y
          · subst hvy; rw [if_neg hvx, if_pos rfl]
            rcases h67 u (mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩) with hu6 | hu6 <;>
              (rw [hu6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
          · rw [if_neg hvx, if_neg hvy]
            exact hadj u (mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩)
              v (mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hv⟩⟩) huv h

private lemma twofree_add_three {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6))
    (hsym : ∀ u v, adj u v → adj v u) (hle5 : S.card ≤ 5)
    (x y z : α) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cx cy cz : Fin 6) (hcx : cx ∈ av x) (hcy : cy ∈ av y) (hcz : cz ∈ av z)
    (hcxy : ¬ adj x y ∨ cx ≠ cy) (hcxz : ¬ adj x z ∨ cx ≠ cz) (hcyz : ¬ adj y z ∨ cy ≠ cz) :
    TwoFreeCol S adj av := by
  let R := ((S.erase x).erase y).erase z
  have hR2 : R.card ≤ 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, mem_erase.mpr ⟨hxz.symm, hz⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx]; omega
  obtain ⟨col, hok, hadj⟩ := twofree_tri_free_le4 R.card (by omega) R adj (fun _ => ∅) hsym rfl
    (fun a ha b hb c hc hab hac hbc _ _ _ => by
      have h3 : 3 ≤ R.card := by
        have hsub : ({a, b, c} : Finset α) ⊆ R := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
        have hc3 : ({a, b, c} : Finset α).card = 3 := by
          rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
        exact hc3 ▸ card_le_card hsub
      omega)
  have h67 : ∀ u ∈ R, col u = 6 ∨ col u = 7 := fun u hu => by
    rcases hok u hu with h | h | ⟨c', hc', _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hc' (notMem_empty _)
  refine ⟨fun u => if u = x then ⟨cx.1, by omega⟩ else if u = y then ⟨cy.1, by omega⟩ else if u = z then ⟨cz.1, by omega⟩ else col u, ?_, ?_⟩
  · intro u hu
    dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl]; exact Or.inr (Or.inr ⟨cx, hcx, rfl⟩)
    · by_cases huy : u = y
      · subst huy; rw [if_neg hux, if_pos rfl]; exact Or.inr (Or.inr ⟨cy, hcy, rfl⟩)
      · by_cases huz : u = z
        · subst huz; rw [if_neg hux, if_neg huy, if_pos rfl]; exact Or.inr (Or.inr ⟨cz, hcz, rfl⟩)
        · rw [if_neg hux, if_neg huy, if_neg huz]
          rcases h67 u (mem_erase.mpr ⟨huz, mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩⟩) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
  · intro u hu v hv huv h
    dsimp only
    have hlt6 : ∀ (c : Fin 6) (w : α), w ∈ R → (⟨c.1, by omega⟩ : Fin 8) ≠ col w := fun c w hw => by
      rcases h67 w hw with hw6 | hw6 <;> (rw [hw6]; intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
    have hpair : ∀ (c1 c2 : Fin 6), (¬ adj u v ∨ c1 ≠ c2) → (⟨c1.1, by omega⟩ : Fin 8) ≠ ⟨c2.1, by omega⟩ := fun c1 c2 hp => by
      rcases hp with hna | hne
      · exact absurd h hna
      · intro heq; exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl, if_neg huv.symm]
      by_cases hvy : v = y
      · subst hvy; rw [if_pos rfl]; exact hpair cx cy hcxy
      · by_cases hvz : v = z
        · subst hvz; rw [if_neg hvy, if_pos rfl]; exact hpair cx cz hcxz
        · rw [if_neg hvy, if_neg hvz]; exact hlt6 cx v (mem_erase.mpr ⟨hvz, mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨huv.symm, hv⟩⟩⟩)
    · by_cases huy : u = y
      · subst huy; rw [if_neg hux, if_pos rfl]
        by_cases hvx : v = x
        · subst hvx; rw [if_pos rfl]; exact (hpair cx cy (by rcases hcxy with hna|hne; exact Or.inl (fun h' => hna (hsym _ _ h')); exact Or.inr hne)).symm
        · by_cases hvz : v = z
          · subst hvz; rw [if_neg hvx, if_neg huv.symm, if_pos rfl]; exact hpair cy cz hcyz
          · rw [if_neg hvx, if_neg huv.symm, if_neg hvz]; exact hlt6 cy v (mem_erase.mpr ⟨hvz, mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨hvx, hv⟩⟩⟩)
      · by_cases huz : u = z
        · subst huz; rw [if_neg hux, if_neg huy, if_pos rfl]
          by_cases hvx : v = x
          · subst hvx; rw [if_pos rfl]; exact (hpair cx cz (by rcases hcxz with hna|hne; exact Or.inl (fun h' => hna (hsym _ _ h')); exact Or.inr hne)).symm
          · by_cases hvy : v = y
            · subst hvy; rw [if_neg hvx, if_pos rfl]; exact (hpair cy cz (by rcases hcyz with hna|hne; exact Or.inl (fun h' => hna (hsym _ _ h')); exact Or.inr hne)).symm
            · rw [if_neg hvx, if_neg hvy, if_neg huv.symm]; exact hlt6 cz v (mem_erase.mpr ⟨huv.symm, mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hv⟩⟩⟩)
        · rw [if_neg hux, if_neg huy, if_neg huz]
          have huR : u ∈ R := mem_erase.mpr ⟨huz, mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩⟩
          by_cases hvx : v = x
          · subst hvx; rw [if_pos rfl]; exact (hlt6 cx u huR).symm
          · by_cases hvy : v = y
            · subst hvy; rw [if_neg hvx, if_pos rfl]; exact (hlt6 cy u huR).symm
            · by_cases hvz : v = z
              · subst hvz; rw [if_neg hvx, if_neg hvy, if_pos rfl]; exact (hlt6 cz u huR).symm
              · rw [if_neg hvx, if_neg hvy, if_neg hvz]
                exact hadj u huR v (mem_erase.mpr ⟨hvz, mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hv⟩⟩⟩) huv h

private lemma noK3_of_sub_nonadj {α : Type*} [DecidableEq α]
    (R : Finset α) (adj : α → α → Prop) (hsym : ∀ u v, adj u v → adj v u)
    (p q r : α) (hsub : R ⊆ {p, q, r}) (hna : ¬ adj p q) :
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c → adj a b → adj a c → adj b c → False := by
  intro a ha b hb c hc hab hac hbc h1 h2 h3
  have ha' := hsub ha; have hb' := hsub hb; have hc' := hsub hc
  simp only [mem_insert, mem_singleton] at ha' hb' hc'
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;> rcases hc' with rfl|rfl|rfl <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl
          | exact hna h1 | exact hna (hsym _ _ h1)
          | exact hna h2 | exact hna (hsym _ _ h2)
          | exact hna h3 | exact hna (hsym _ _ h3)

private lemma noK3_of_card_le2 {α : Type*} [DecidableEq α]
    (R : Finset α) (adj : α → α → Prop) (h2 : R.card ≤ 2) :
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c → adj a b → adj a c → adj b c → False := by
  intro a ha b hb c hc hab hac hbc _ _ _
  have hsub : ({a, b, c} : Finset α) ⊆ R := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hc3 : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have := card_le_card hsub; omega

private lemma k4_pair_diff_cols {α : Type*} [DecidableEq α]
    (av : α → Finset (Fin 6)) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hU2 : 2 ≤ (av a ∪ av b ∪ av c ∪ av d).card)
    (hT : ∀ x y z : α, ({x, y, z} : Finset α) ⊆ {a, b, c, d} → x ≠ y → x ≠ z → y ≠ z →
      (av x ∪ av y ∪ av z).Nonempty) :
    ∃ u ∈ ({a, b, c, d} : Finset α), ∃ v ∈ ({a, b, c, d} : Finset α), u ≠ v ∧
      ∃ cu ∈ av u, ∃ cv ∈ av v, cu ≠ cv := by
  let Q : Finset α := {a, b, c, d}
  have hUeq : av a ∪ av b ∪ av c ∪ av d = Q.biUnion av := by
    ext col; simp [Q]
  rw [hUeq] at hU2
  obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < (Q.biUnion av).card)
  obtain ⟨c2, hc2, h12⟩ := Finset.exists_mem_ne (by omega : 1 < (Q.biUnion av).card) c1
  obtain ⟨u, huQ, hc1u⟩ := mem_biUnion.mp hc1
  obtain ⟨v, hvQ, hc2v⟩ := mem_biUnion.mp hc2
  by_cases huv : u = v
  · subst huv
    have hcardQ : Q.card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    have hcardE : (Q.erase u).card = 3 := by rw [card_erase_of_mem huQ, hcardQ]
    obtain ⟨x, y, z, hxy, hxz, hyz, hEeq⟩ := Finset.card_eq_three.mp hcardE
    have hsub : ({x, y, z} : Finset α) ⊆ Q := by rw [← hEeq]; exact erase_subset _ _
    obtain ⟨cw, hcw⟩ := hT x y z hsub hxy hxz hyz
    have hw_ex : ∃ w ∈ Q.erase u, cw ∈ av w := by
      rw [hEeq]; simp only [mem_union] at hcw
      rcases hcw with (h|h)|h
      · exact ⟨x, by simp, h⟩
      · exact ⟨y, by simp, h⟩
      · exact ⟨z, by simp, h⟩
    obtain ⟨w, hwE, hcw_w⟩ := hw_ex
    obtain ⟨hwu, hwQ⟩ := mem_erase.mp hwE
    by_cases h1w : c1 = cw
    · exact ⟨u, huQ, w, hwQ, hwu.symm, c2, hc2v, cw, hcw_w, h1w ▸ h12⟩
    · exact ⟨u, huQ, w, hwQ, hwu.symm, c1, hc1u, cw, hcw_w, h1w⟩
  · exact ⟨u, huQ, v, hvQ, huv, c1, hc1u, c2, hc2v, h12.symm⟩

private lemma hall3_of_card5 {α : Type*} [DecidableEq α]
    (V : Finset α) (av : α → Finset (Fin 6)) (hV5 : V.card = 5)
    (hT : ∀ T : Finset α, T ⊆ V → T.card = 3 → (T.biUnion av).Nonempty)
    (hQ : ∀ Q : Finset α, Q ⊆ V → Q.card = 4 → 2 ≤ (Q.biUnion av).card)
    (hU3 : 3 ≤ (V.biUnion av).card) :
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ cx ∈ av x, ∃ cy ∈ av y, ∃ cz ∈ av z, cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz := by
  obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < (V.biUnion av).card)
  obtain ⟨c2, hc2E⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hc1]; omega : 0 < ((V.biUnion av).erase c1).card)
  obtain ⟨h21, hc2⟩ := mem_erase.mp hc2E
  obtain ⟨c3, hc3E⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hc2E, card_erase_of_mem hc1]; omega : 0 < (((V.biUnion av).erase c1).erase c2).card)
  obtain ⟨h32, hc3E1⟩ := mem_erase.mp hc3E
  obtain ⟨h31, hc3⟩ := mem_erase.mp hc3E1
  obtain ⟨v1, hv1, h1⟩ := mem_biUnion.mp hc1
  obtain ⟨v2, hv2, h2⟩ := mem_biUnion.mp hc2
  obtain ⟨v3, hv3, h3⟩ := mem_biUnion.mp hc3
  have htwo_one : ∀ u w : α, u ∈ V → w ∈ V → u ≠ w →
      ∀ a1 a2 a3 : Fin 6, a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      a1 ∈ av u → a2 ∈ av u → a3 ∈ av w →
      ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ cx ∈ av x, ∃ cy ∈ av y, ∃ cz ∈ av z, cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz := by
    intro u w hu hw huw a1 a2 a3 ha12 ha13 ha23 hu1 hu2 hw3
    have hQu : 2 ≤ ((V.erase u).biUnion av).card := hQ (V.erase u) (erase_subset _ _) (by rw [card_erase_of_mem hu, hV5])
    obtain ⟨c', hc', hc'3⟩ := Finset.exists_mem_ne (by omega : 1 < ((V.erase u).biUnion av).card) a3
    obtain ⟨z, hzE, hcz⟩ := mem_biUnion.mp hc'
    obtain ⟨hzu, hzV⟩ := mem_erase.mp hzE
    by_cases hzw : z = w
    · subst hzw
      have hTne := hT ((V.erase u).erase z) (Subset.trans (erase_subset _ _) (erase_subset _ _))
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨huw.symm, hw⟩), card_erase_of_mem hu, hV5])
      obtain ⟨ct, hct⟩ := hTne
      obtain ⟨t, htE, hct_t⟩ := mem_biUnion.mp hct
      obtain ⟨htz, htE1⟩ := mem_erase.mp htE
      obtain ⟨htu, htV⟩ := mem_erase.mp htE1
      by_cases hta3 : ct = a3
      · by_cases h1c' : a1 = c'
        · exact ⟨u, hu, z, hw, t, htV, huw, htu.symm, htz.symm, a2, hu2, c', hcz, ct, hct_t,
            h1c' ▸ ha12.symm, hta3.symm ▸ ha23, hta3.symm ▸ hc'3⟩
        · exact ⟨u, hu, z, hw, t, htV, huw, htu.symm, htz.symm, a1, hu1, c', hcz, ct, hct_t,
            h1c', hta3.symm ▸ ha13, hta3.symm ▸ hc'3⟩
      · by_cases h1t : a1 = ct
        · exact ⟨u, hu, z, hw, t, htV, huw, htu.symm, htz.symm, a2, hu2, a3, hw3, ct, hct_t,
            ha23, h1t ▸ ha12.symm, Ne.symm hta3⟩
        · exact ⟨u, hu, z, hw, t, htV, huw, htu.symm, htz.symm, a1, hu1, a3, hw3, ct, hct_t,
            ha13, h1t, Ne.symm hta3⟩
    · by_cases h1c' : a1 = c'
      · exact ⟨u, hu, w, hw, z, hzV, huw, hzu.symm, Ne.symm hzw, a2, hu2, a3, hw3, c', hcz,
          ha23, h1c' ▸ ha12.symm, hc'3.symm⟩
      · exact ⟨u, hu, w, hw, z, hzV, huw, hzu.symm, Ne.symm hzw, a1, hu1, a3, hw3, c', hcz,
          ha13, h1c', hc'3.symm⟩
  by_cases h12v : v1 = v2
  · subst h12v
    by_cases h13v : v1 = v3
    · subst h13v
      have hQu : 2 ≤ ((V.erase v1).biUnion av).card := hQ (V.erase v1) (erase_subset _ _) (by rw [card_erase_of_mem hv1, hV5])
      obtain ⟨d1, hd1⟩ := Finset.card_pos.mp (by omega : 0 < ((V.erase v1).biUnion av).card)
      obtain ⟨d2, hd2, hd21⟩ := Finset.exists_mem_ne (by omega : 1 < ((V.erase v1).biUnion av).card) d1
      obtain ⟨w, hwE, hdw⟩ := mem_biUnion.mp hd1; obtain ⟨hw1, hwV⟩ := mem_erase.mp hwE
      obtain ⟨z, hzE, hdz⟩ := mem_biUnion.mp hd2; obtain ⟨hz1, hzV⟩ := mem_erase.mp hzE
      have hpick3 : ∀ p q : Fin 6, ∃ cu ∈ av v1, cu ≠ p ∧ cu ≠ q := fun p q => by
        by_cases hp1 : c1 = p
        · by_cases hq2 : c2 = q
          · exact ⟨c3, h3, hp1 ▸ h31, hq2 ▸ h32⟩
          · exact ⟨c2, h2, hp1 ▸ h21, hq2⟩
        · by_cases hq1 : c1 = q
          · by_cases hp2 : c2 = p
            · exact ⟨c3, h3, hp2 ▸ h32, hq1 ▸ h31⟩
            · exact ⟨c2, h2, hp2, hq1 ▸ h21⟩
          · exact ⟨c1, h1, hp1, hq1⟩
      by_cases hwz : w = z
      · subst hwz
        have hTne := hT ((V.erase v1).erase w) (Subset.trans (erase_subset _ _) (erase_subset _ _))
          (by rw [card_erase_of_mem hwE, card_erase_of_mem hv1, hV5])
        obtain ⟨ct, hct⟩ := hTne
        obtain ⟨t, htE, hct_t⟩ := mem_biUnion.mp hct
        obtain ⟨htw, htE1⟩ := mem_erase.mp htE; obtain ⟨ht1, htV⟩ := mem_erase.mp htE1
        by_cases htd1 : ct = d1
        · obtain ⟨cu, hcu, hcu2, hcut⟩ := hpick3 d2 ct
          exact ⟨v1, hv1, w, hwV, t, htV, hw1.symm, ht1.symm, htw.symm, cu, hcu, d2, hdz, ct, hct_t, hcu2, hcut, htd1.symm ▸ hd21⟩
        · obtain ⟨cu, hcu, hcu1, hcut⟩ := hpick3 d1 ct
          exact ⟨v1, hv1, w, hwV, t, htV, hw1.symm, ht1.symm, htw.symm, cu, hcu, d1, hdw, ct, hct_t, hcu1, hcut, Ne.symm htd1⟩
      · obtain ⟨cu, hcu, hcu1, hcu2⟩ := hpick3 d1 d2
        exact ⟨v1, hv1, w, hwV, z, hzV, hw1.symm, hz1.symm, hwz, cu, hcu, d1, hdw, d2, hdz, hcu1, hcu2, hd21.symm⟩
    · exact htwo_one v1 v3 hv1 hv3 h13v c1 c2 c3 h21.symm h31.symm h32.symm h1 h2 h3
  · by_cases h13v : v1 = v3
    · subst h13v; exact htwo_one v1 v2 hv1 hv2 h12v c1 c3 c2 h31.symm h21.symm h32 h1 h3 h2
    · by_cases h23v : v2 = v3
      · subst h23v; exact htwo_one v2 v1 hv2 hv1 (Ne.symm h12v) c2 c3 c1 h32.symm h21 h31 h2 h3 h1
      · exact ⟨v1, hv1, v2, hv2, v3, hv3, h12v, h13v, h23v, c1, h1, c2, h2, c3, h3, h21.symm, h31.symm, h32.symm⟩

private lemma twofree_col_le5 {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (av : α → Finset (Fin 6))
    (hsym : ∀ u v, adj u v → adj v u) (hle5 : S.card ≤ 5)
    (hnoK3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      adj a b → adj a c → adj b c → (av a ∪ av b ∪ av c).Nonempty)
    (hnoK4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      adj a b → adj a c → adj a d → adj b c → adj b d → adj c d →
      2 ≤ (av a ∪ av b ∪ av c ∪ av d).card)
    (hnoC5 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      adj a b → adj b c → adj c d → adj d e → adj e a →
      ¬ adj a c → ¬ adj a d → ¬ adj b d → ¬ adj b e → ¬ adj c e →
      (av a ∪ av b ∪ av c ∪ av d ∪ av e).Nonempty)
    (hnoO1 : ∀ v0 ∈ S, ∀ v1 ∈ S, ∀ v2 ∈ S, ∀ v3 ∈ S, ∀ v4 ∈ S,
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 → v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
      adj v0 v1 → adj v0 v2 → adj v0 v3 → adj v0 v4 → adj v1 v2 → adj v1 v4 → adj v2 v3 →
      ¬ adj v3 v4 → ¬ adj v1 v3 → ¬ adj v2 v4 →
      av v0 = ∅ → av v3 = ∅ → av v4 = ∅ →
      ∀ c : Fin 6, av v1 = {c} → av v2 = {c} → False)
    (hnoO2 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      adj a b → adj a c → adj a d → adj b c → adj b d → adj c d →
      adj e b → adj e c → adj e d →
      3 ≤ (av a ∪ av b ∪ av c ∪ av d ∪ av e).card) :
    TwoFreeCol S adj av := by
  by_cases hle4 : S.card ≤ 4
  · by_cases hexK3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj a b ∧ adj a c ∧ adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h1, h2, h3⟩ := hexK3
      have hsolve3 : ∀ x y z : α, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
          adj x y → adj x z → adj y z → (av x).Nonempty → TwoFreeCol S adj av := by
        intro x y z hx hy hz hxy hxz hyz hxyA hxzA hyzA ⟨cx, hcx⟩
        by_cases hrem : ∃ p ∈ S.erase x, ∃ q ∈ S.erase x, ∃ r ∈ S.erase x,
            p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ adj p q ∧ adj p r ∧ adj q r
        · obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, hpqA, hprA, hqrA⟩ := hrem
          have hSe : (S.erase x).card = 3 := by
            have h3' : ({p, q, r} : Finset α).card = 3 := by rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
            have hle3 : 3 ≤ (S.erase x).card := h3' ▸ card_le_card (insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr)))
            rw [card_erase_of_mem hx] at hle3 ⊢; omega
          have hS4 : S.card = 4 := by rw [card_erase_of_mem hx] at hSe; omega
          have hSeq : S = {x, p, q, r} := by
            have hsub4 : ({x, p, q, r} : Finset α) ⊆ S :=
              insert_subset hx (insert_subset (mem_erase.mp hp).2 (insert_subset (mem_erase.mp hq).2 (singleton_subset_iff.mpr (mem_erase.mp hr).2)))
            have hc4 : ({x, p, q, r} : Finset α).card = 4 := by
              rw [card_insert_of_notMem (by simp [(mem_erase.mp hp).1.symm, (mem_erase.mp hq).1.symm, (mem_erase.mp hr).1.symm]),
                  card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
            exact (eq_of_subset_of_card_le hsub4 (by omega)).symm
          have hpS := (mem_erase.mp hp).2; have hqS := (mem_erase.mp hq).2; have hrS := (mem_erase.mp hr).2
          have hxp := (mem_erase.mp hp).1.symm; have hxq := (mem_erase.mp hq).1.symm; have hxr := (mem_erase.mp hr).1.symm
          by_cases hall : adj x p ∧ adj x q ∧ adj x r
          · have hU2 := hnoK4 x hx p hpS q hqS r hrS hxp hxq hxr hpq hpr hqr hall.1 hall.2.1 hall.2.2 hpqA hprA hqrA
            have hT : ∀ u v w : α, ({u, v, w} : Finset α) ⊆ {x, p, q, r} → u ≠ v → u ≠ w → v ≠ w →
                (av u ∪ av v ∪ av w).Nonempty := by
              intro u v w hsub huv huw hvw
              have huS : u ∈ S := hSeq ▸ hsub (by simp); have hvS : v ∈ S := hSeq ▸ hsub (by simp); have hwS : w ∈ S := hSeq ▸ hsub (by simp)
              have hadj_all : ∀ s ∈ ({x, p, q, r} : Finset α), ∀ t ∈ ({x, p, q, r} : Finset α), s ≠ t → adj s t := by
                intro s hs t ht hst
                simp only [mem_insert, mem_singleton] at hs ht
                rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;>
                  first | exact absurd rfl hst | exact hall.1 | exact hall.2.1 | exact hall.2.2
                        | exact hsym _ _ hall.1 | exact hsym _ _ hall.2.1 | exact hsym _ _ hall.2.2
                        | exact hpqA | exact hprA | exact hqrA | exact hsym _ _ hpqA | exact hsym _ _ hprA | exact hsym _ _ hqrA
              exact hnoK3 u huS v hvS w hwS huv huw hvw (hadj_all u (hsub (by simp)) v (hsub (by simp)) huv)
                (hadj_all u (hsub (by simp)) w (hsub (by simp)) huw) (hadj_all v (hsub (by simp)) w (hsub (by simp)) hvw)
            obtain ⟨u, huQ, v, hvQ, huv, cu, hcu, cv, hcv, hcuv⟩ := k4_pair_diff_cols av x p q r hxp hxq hxr hpq hpr hqr hU2 hT
            have huS : u ∈ S := hSeq ▸ huQ; have hvS : v ∈ S := hSeq ▸ hvQ
            exact twofree_add_two_tri_free S adj av hsym hle5 u v huS hvS huv cu cv hcu hcv (Or.inr hcuv)
              (noK3_of_card_le2 _ _ (by rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvS⟩), card_erase_of_mem huS, hS4]))
          · obtain ⟨cw, hcw⟩ := hnoK3 p hpS q hqS r hrS hpq hpr hqr hpqA hprA hqrA
            have htry_non : ∀ u v w : α, S = {x, u, v, w} → u ≠ x → v ≠ x → w ≠ x → u ≠ v → u ≠ w → v ≠ w →
                ¬ adj x u → (av u ∪ av v ∪ av w).Nonempty → TwoFreeCol S adj av := by
              intro u v w hS' hux hvx hwx huv huw hvw hnxu ⟨c0, hc0⟩
              have huS : u ∈ S := by rw [hS']; simp
              have hvS : v ∈ S := by rw [hS']; simp
              have hwS : w ∈ S := by rw [hS']; simp
              simp only [mem_union] at hc0
              rcases hc0 with (h|h)|h
              · exact twofree_add_two_tri_free S adj av hsym hle5 x u hx huS hux.symm cx c0 hcx h (Or.inl hnxu)
                  (noK3_of_card_le2 _ _ (by rw [card_erase_of_mem (mem_erase.mpr ⟨hux, huS⟩), card_erase_of_mem hx, hS4]))
              · refine twofree_add_one_tri_free S adj av hsym hle5 v hvS c0 h
                  (noK3_of_sub_nonadj _ adj hsym x u w ?_ hnxu)
                intro t ht; have htS := (mem_erase.mp ht).2; rw [hS'] at htS
                simp only [mem_insert, mem_singleton] at htS ⊢
                rcases htS with rfl|rfl|rfl|rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd rfl (mem_erase.mp ht).1
                · exact Or.inr (Or.inr rfl)
              · refine twofree_add_one_tri_free S adj av hsym hle5 w hwS c0 h
                  (noK3_of_sub_nonadj _ adj hsym x u v ?_ hnxu)
                intro t ht; have htS := (mem_erase.mp ht).2; rw [hS'] at htS
                simp only [mem_insert, mem_singleton] at htS ⊢
                rcases htS with rfl|rfl|rfl|rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd rfl (mem_erase.mp ht).1
            by_cases h1' : adj x p
            · by_cases h2' : adj x q
              · have h3' : ¬ adj x r := fun h => hall ⟨h1', h2', h⟩
                exact htry_non r p q (by rw [hSeq]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp))
                  hxr.symm hxp.symm hxq.symm hpr.symm hqr.symm hpq h3'
                  ⟨cw, by simp only [mem_union] at hcw ⊢; rcases hcw with (h|h)|h; exact Or.inl (Or.inr h); exact Or.inr h; exact Or.inl (Or.inl h)⟩
              · exact htry_non q p r (by rw [hSeq]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp))
                  hxq.symm hxp.symm hxr.symm hpq.symm hqr hpr h2'
                  ⟨cw, by simp only [mem_union] at hcw ⊢; rcases hcw with (h|h)|h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
            · exact htry_non p q r hSeq hxp.symm hxq.symm hxr.symm hpq hpr hqr h1' ⟨cw, hcw⟩
        · push Not at hrem
          exact twofree_add_one_tri_free S adj av hsym hle5 x hx cx hcx hrem
      obtain ⟨c0, hc0⟩ := hnoK3 a ha b hb c hc hab hac hbc h1 h2 h3
      simp only [mem_union] at hc0
      rcases hc0 with (h|h)|h
      · exact hsolve3 a b c ha hb hc hab hac hbc h1 h2 h3 ⟨c0, h⟩
      · exact hsolve3 b a c hb ha hc hab.symm hbc hac (hsym _ _ h1) h3 h2 ⟨c0, h⟩
      · exact hsolve3 c a b hc ha hb hac.symm hbc.symm hab (hsym _ _ h2) (hsym _ _ h3) h1 ⟨c0, h⟩
    · push Not at hexK3
      exact twofree_tri_free_le4 S.card hle4 S adj av hsym rfl hexK3
  have hS5 : S.card = 5 := by omega
  have hsub3_er2 : ∀ p1 p2 p3 p4 p5 : α, S = {p1, p2, p3, p4, p5} →
      (S.erase p1).erase p2 ⊆ {p3, p4, p5} := by
    intro p1 p2 p3 p4 p5 hSeq t ht
    obtain ⟨ht2, ht1⟩ := mem_erase.mp ht; obtain ⟨ht1', htS⟩ := mem_erase.mp ht1
    rw [hSeq] at htS; simp only [mem_insert, mem_singleton] at htS ⊢
    rcases htS with rfl|rfl|rfl|rfl|rfl
    · exact absurd rfl ht1'
    · exact absurd rfl ht2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  -- Subcase 2A: S has a K4
  by_cases hexK4 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
      habA, hacA, hadA, hbcA, hbdA, hcdA⟩ := hexK4
    let Q : Finset α := {a, b, c, d}
    have hQsub : Q ⊆ S := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    have hQ4 : Q.card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    have hsd1 : (S \ Q).card = 1 := by
      have hsp := card_sdiff_add_card_inter S Q
      rw [Finset.inter_eq_right.mpr hQsub, hS5, hQ4] at hsp; omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsd1
    have he_sd : e ∈ S \ Q := he_eq.symm ▸ mem_singleton_self e
    obtain ⟨heS, heQ⟩ := mem_sdiff.mp he_sd
    have hea : e ≠ a := fun h => heQ (h ▸ by simp [Q])
    have heb : e ≠ b := fun h => heQ (h ▸ by simp [Q])
    have hec : e ≠ c := fun h => heQ (h ▸ by simp [Q])
    have hed : e ≠ d := fun h => heQ (h ▸ by simp [Q])
    have hSeq : S = {a, b, c, d, e} := by
      have hsub5 : ({a, b, c, d, e} : Finset α) ⊆ S :=
        insert_subset ha (insert_subset hb (insert_subset hc (insert_subset hd (singleton_subset_iff.mpr heS))))
      have hc5 : ({a, b, c, d, e} : Finset α).card = 5 := by
        rw [card_insert_of_notMem (by simp [hab, hac, had, hea.symm]),
            card_insert_of_notMem (by simp [hbc, hbd, heb.symm]),
            card_insert_of_notMem (by simp [hcd, hec.symm]), card_pair hed.symm]
      exact (eq_of_subset_of_card_le hsub5 (by omega)).symm
    have hQadj : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → adj x y := by
      intro x hx y hy hxy
      simp only [Q, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
        first | exact absurd rfl hxy | exact habA | exact hacA | exact hadA | exact hbcA | exact hbdA | exact hcdA
              | exact hsym _ _ habA | exact hsym _ _ hacA | exact hsym _ _ hadA
              | exact hsym _ _ hbcA | exact hsym _ _ hbdA | exact hsym _ _ hcdA
    let NonN := Q.filter fun x => ¬ adj e x
    by_cases hnn2 : 2 ≤ NonN.card
    · have hU2 := hnoK4 a ha b hb c hc d hd hab hac had hbc hbd hcd habA hacA hadA hbcA hbdA hcdA
      have hTQ : ∀ u v w : α, ({u, v, w} : Finset α) ⊆ Q → u ≠ v → u ≠ w → v ≠ w →
          (av u ∪ av v ∪ av w).Nonempty := fun u v w hsub huv huw hvw =>
        hnoK3 u (hQsub (hsub (by simp))) v (hQsub (hsub (by simp))) w (hQsub (hsub (by simp))) huv huw hvw
          (hQadj u (hsub (by simp)) v (hsub (by simp)) huv)
          (hQadj u (hsub (by simp)) w (hsub (by simp)) huw)
          (hQadj v (hsub (by simp)) w (hsub (by simp)) hvw)
      obtain ⟨u, huQ, v, hvQ, huv, cu, hcu, cv, hcv, hcuv⟩ := k4_pair_diff_cols av a b c d hab hac had hbc hbd hcd hU2 hTQ
      have huS := hQsub huQ; have hvS := hQsub hvQ
      have hrem2 : ((Q.erase u).erase v).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvQ⟩), card_erase_of_mem huQ, hQ4]
      obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hrem2
      have hpE : p ∈ (Q.erase u).erase v := hpq_eq.symm ▸ by simp
      have hqE : q ∈ (Q.erase u).erase v := hpq_eq.symm ▸ by simp
      have hpQ : p ∈ Q := (mem_erase.mp (mem_erase.mp hpE).2).2
      have hqQ : q ∈ Q := (mem_erase.mp (mem_erase.mp hqE).2).2
      have hpS := hQsub hpQ; have hqS := hQsub hqQ
      have hpv : p ≠ v := (mem_erase.mp hpE).1; have hpu : p ≠ u := (mem_erase.mp (mem_erase.mp hpE).2).1
      have hqv : q ≠ v := (mem_erase.mp hqE).1; have hqu : q ≠ u := (mem_erase.mp (mem_erase.mp hqE).2).1
      have hep : e ≠ p := fun h => heQ (h ▸ hpQ); have heq' : e ≠ q := fun h => heQ (h ▸ hqQ)
      have heu : e ≠ u := fun h => heQ (h ▸ huQ); have hev : e ≠ v := fun h => heQ (h ▸ hvQ)
      have hQ_uvpq : Q = {u, v, p, q} := by
        have hsub : ({u, v, p, q} : Finset α) ⊆ Q := insert_subset huQ (insert_subset hvQ (insert_subset hpQ (singleton_subset_iff.mpr hqQ)))
        have hc : ({u, v, p, q} : Finset α).card = 4 := by
          rw [card_insert_of_notMem (by simp [huv, hpu.symm, hqu.symm]),
              card_insert_of_notMem (by simp [hpv.symm, hqv.symm]), card_pair hpq]
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      have hS_uvpqe : S = {u, v, p, q, e} := by
        have hsub5 : ({u, v, p, q, e} : Finset α) ⊆ S :=
          insert_subset huS (insert_subset hvS (insert_subset hpS (insert_subset hqS (singleton_subset_iff.mpr heS))))
        have hc5 : ({u, v, p, q, e} : Finset α).card = 5 := by
          rw [card_insert_of_notMem (by simp [huv, hpu.symm, hqu.symm, heu.symm]),
              card_insert_of_notMem (by simp [hpv.symm, hqv.symm, hev.symm]),
              card_insert_of_notMem (by simp [hpq, hep.symm]), card_pair heq'.symm]
        exact (eq_of_subset_of_card_le hsub5 (by omega)).symm
      by_cases hepA : adj e p
      · by_cases heqA : adj e q
        · have hsub_nn : NonN ⊆ {u, v} := by
            intro x hx; obtain ⟨hxQ, hxna⟩ := mem_filter.mp hx
            rw [hQ_uvpq] at hxQ; simp only [mem_insert, mem_singleton] at hxQ ⊢
            rcases hxQ with rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hepA hxna
            · exact absurd heqA hxna
          have hnn_eq : NonN = {u, v} := eq_of_subset_of_card_le hsub_nn (by rw [card_pair huv]; omega)
          have huNN : u ∈ NonN := by rw [hnn_eq]; simp
          have hvNN : v ∈ NonN := by rw [hnn_eq]; simp
          have hneu : ¬ adj e u := (mem_filter.mp huNN).2
          have hnev : ¬ adj e v := (mem_filter.mp hvNN).2
          obtain ⟨cw, hcw⟩ := hnoK3 e heS p hpS q hqS hep heq' hpq hepA heqA (hQadj p hpQ q hqQ hpq)
          simp only [mem_union] at hcw
          rcases hcw with (h|h)|h
          · exact twofree_add_three S adj av hsym hle5 u v e huS hvS heS huv heu.symm hev.symm cu cv cw hcu hcv h
              (Or.inr hcuv) (Or.inl (fun h' => hneu (hsym _ _ h'))) (Or.inl (fun h' => hnev (hsym _ _ h')))
          · by_cases hcuw : cu = cw
            · refine twofree_add_two_tri_free S adj av hsym hle5 p v hpS hvS hpv cw cv h hcv (Or.inr (hcuw ▸ hcuv))
                (noK3_of_sub_nonadj _ adj hsym e u q ?_ hneu)
              exact hsub3_er2 p v e u q (by rw [hS_uvpqe]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            · refine twofree_add_two_tri_free S adj av hsym hle5 p u hpS huS hpu cw cu h hcu (Or.inr (Ne.symm hcuw))
                (noK3_of_sub_nonadj _ adj hsym e v q ?_ hnev)
              exact hsub3_er2 p u e v q (by rw [hS_uvpqe]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
          · by_cases hcuw : cu = cw
            · refine twofree_add_two_tri_free S adj av hsym hle5 q v hqS hvS hqv cw cv h hcv (Or.inr (hcuw ▸ hcuv))
                (noK3_of_sub_nonadj _ adj hsym e u p ?_ hneu)
              exact hsub3_er2 q v e u p (by rw [hS_uvpqe]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
            · refine twofree_add_two_tri_free S adj av hsym hle5 q u hqS huS hqu cw cu h hcu (Or.inr (Ne.symm hcuw))
                (noK3_of_sub_nonadj _ adj hsym e v p ?_ hnev)
              exact hsub3_er2 q u e v p (by rw [hS_uvpqe]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
        · exact twofree_add_two_tri_free S adj av hsym hle5 u v huS hvS huv cu cv hcu hcv (Or.inr hcuv)
            (noK3_of_sub_nonadj _ adj hsym e q p
              (hsub3_er2 u v e q p (by rw [hS_uvpqe]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) heqA)
      · exact twofree_add_two_tri_free S adj av hsym hle5 u v huS hvS huv cu cv hcu hcv (Or.inr hcuv)
          (noK3_of_sub_nonadj _ adj hsym e p q
            (hsub3_er2 u v e p q (by rw [hS_uvpqe]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hepA)
    · have hsolve_k5e : ∀ x y z w : α, Q = {x, y, z, w} →
          x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
          adj e y → adj e z → adj e w → TwoFreeCol S adj av := by
        intro x y z w hQ' hxy hxz hxw hyz hyw hzw hey hez hew
        have hxQ : x ∈ Q := by rw [hQ']; simp
        have hyQ : y ∈ Q := by rw [hQ']; simp
        have hzQ : z ∈ Q := by rw [hQ']; simp
        have hwQ : w ∈ Q := by rw [hQ']; simp
        have hxS := hQsub hxQ; have hyS := hQsub hyQ; have hzS := hQsub hzQ; have hwS := hQsub hwQ
        have hex : e ≠ x := fun h => heQ (h ▸ hxQ); have hey' : e ≠ y := fun h => heQ (h ▸ hyQ)
        have hez' : e ≠ z := fun h => heQ (h ▸ hzQ); have hew' : e ≠ w := fun h => heQ (h ▸ hwQ)
        have hS' : S = {x, y, z, w, e} := by
          have hsub : ({x, y, z, w, e} : Finset α) ⊆ S :=
            insert_subset hxS (insert_subset hyS (insert_subset hzS (insert_subset hwS (singleton_subset_iff.mpr heS))))
          have hc : ({x, y, z, w, e} : Finset α).card = 5 := by
            rw [card_insert_of_notMem (by simp [hxy, hxz, hxw, hex.symm]),
                card_insert_of_notMem (by simp [hyz, hyw, hey'.symm]),
                card_insert_of_notMem (by simp [hzw, hez'.symm]), card_pair hew'.symm]
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        have hU3 : 3 ≤ (S.biUnion av).card := by
          have h0 := hnoO2 x hxS y hyS z hzS w hwS e heS hxy hxz hxw hex.symm hyz hyw hey'.symm hzw hez'.symm hew'.symm
            (hQadj x hxQ y hyQ hxy) (hQadj x hxQ z hzQ hxz) (hQadj x hxQ w hwQ hxw)
            (hQadj y hyQ z hzQ hyz) (hQadj y hyQ w hwQ hyw) (hQadj z hzQ w hwQ hzw) hey hez hew
          have heq : av x ∪ av y ∪ av z ∪ av w ∪ av e = S.biUnion av := by
            rw [hS']; ext col; simp
          exact heq ▸ h0
        have hadj_ne : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ ((u = x ∧ v = e) ∨ (u = e ∧ v = x)) → adj u v := by
          intro u hu v hv huv hnot
          rw [hS'] at hu hv; simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl <;>
            first | exact absurd rfl huv | exact absurd (Or.inl ⟨rfl, rfl⟩) hnot | exact absurd (Or.inr ⟨rfl, rfl⟩) hnot
                  | exact hey | exact hez | exact hew | exact hsym _ _ hey | exact hsym _ _ hez | exact hsym _ _ hew
                  | exact hQadj _ (hQ' ▸ by simp) _ (hQ' ▸ by simp) huv
        by_cases hexA : adj e x
        · have hall_adj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v := fun u hu v hv huv => by
            by_cases hxe : (u = x ∧ v = e) ∨ (u = e ∧ v = x)
            · rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsym _ _ hexA; exact hexA
            · exact hadj_ne u hu v hv huv hxe
          obtain ⟨u, hu, v, hv, t, ht, huv, hut, hvt, cu, hcu, cv, hcv, ct, hct, hcuv, hcut, hcvt⟩ :=
            hall3_of_card5 S av hS5
              (fun T hTS hT3 => by
                obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT3
                have hne := hnoK3 p (hTS (by simp)) q (hTS (by simp)) r (hTS (by simp)) hpq hpr hqr
                  (hall_adj _ (hTS (by simp)) _ (hTS (by simp)) hpq)
                  (hall_adj _ (hTS (by simp)) _ (hTS (by simp)) hpr)
                  (hall_adj _ (hTS (by simp)) _ (hTS (by simp)) hqr)
                simpa [or_assoc] using hne)
              (fun Q' hQS hQ'4 => by
                obtain ⟨p, hpQ'⟩ := Finset.card_pos.mp (by omega : 0 < Q'.card)
                obtain ⟨q, r, s, hqr, hqs, hrs, hEq⟩ := Finset.card_eq_three.mp (by rw [card_erase_of_mem hpQ', hQ'4] : (Q'.erase p).card = 3)
                have hqE : q ∈ Q'.erase p := by rw [hEq]; simp
                have hrE : r ∈ Q'.erase p := by rw [hEq]; simp
                have hsE : s ∈ Q'.erase p := by rw [hEq]; simp
                have hpq : p ≠ q := (mem_erase.mp hqE).1.symm
                have hpr : p ≠ r := (mem_erase.mp hrE).1.symm
                have hps : p ≠ s := (mem_erase.mp hsE).1.symm
                have hQ'4eq : Q' = {p, q, r, s} := by rw [← insert_erase hpQ', hEq]
                have h2 := hnoK4 p (hQS (hQ'4eq ▸ by simp)) q (hQS (hQ'4eq ▸ by simp)) r (hQS (hQ'4eq ▸ by simp)) s (hQS (hQ'4eq ▸ by simp))
                  hpq hpr hps hqr hqs hrs
                  (hall_adj _ (hQS (hQ'4eq ▸ by simp)) _ (hQS (hQ'4eq ▸ by simp)) hpq)
                  (hall_adj _ (hQS (hQ'4eq ▸ by simp)) _ (hQS (hQ'4eq ▸ by simp)) hpr)
                  (hall_adj _ (hQS (hQ'4eq ▸ by simp)) _ (hQS (hQ'4eq ▸ by simp)) hps)
                  (hall_adj _ (hQS (hQ'4eq ▸ by simp)) _ (hQS (hQ'4eq ▸ by simp)) hqr)
                  (hall_adj _ (hQS (hQ'4eq ▸ by simp)) _ (hQS (hQ'4eq ▸ by simp)) hqs)
                  (hall_adj _ (hQS (hQ'4eq ▸ by simp)) _ (hQS (hQ'4eq ▸ by simp)) hrs)
                have heq : av p ∪ av q ∪ av r ∪ av s = Q'.biUnion av := by rw [hQ'4eq]; ext col; simp
                exact heq ▸ h2)
              hU3
          exact twofree_add_three S adj av hsym hle5 u v t hu hv ht huv hut hvt cu cv ct hcu hcv hct
            (Or.inr hcuv) (Or.inr hcut) (Or.inr hcvt)
        · have htry_drop : ∀ p q r : α, S = {x, e, p, q, r} →
              p ≠ x → q ≠ x → r ≠ x → p ≠ e → q ≠ e → r ≠ e → p ≠ q → p ≠ r → q ≠ r →
              (({x, e, q, r} : Finset α).biUnion av).card ≤ 1 → TwoFreeCol S adj av := by
            intro p q r hS'' hpx hqx hrx hpe hqe hre hpq hpr hqr hQbad
            have hpS : p ∈ S := by rw [hS'']; simp
            have hqS : q ∈ S := by rw [hS'']; simp
            have hrS : r ∈ S := by rw [hS'']; simp
            have hUsub : S.biUnion av = av p ∪ ({x, e, q, r} : Finset α).biUnion av := by
              rw [hS'']; ext col; simp [or_left_comm]
            have hp2 : 2 ≤ (av p).card := by
              have hle := Finset.card_union_le (av p) (({x, e, q, r} : Finset α).biUnion av)
              rw [← hUsub] at hle; omega
            by_cases hqne : (av q).Nonempty
            · obtain ⟨cq, hcq⟩ := hqne
              obtain ⟨cp, hcp, hcpq⟩ := Finset.exists_mem_ne (by omega : 1 < (av p).card) cq
              exact twofree_add_two_tri_free S adj av hsym hle5 p q hpS hqS hpq cp cq hcp hcq (Or.inr hcpq)
                (noK3_of_sub_nonadj _ adj hsym e x r
                  (hsub3_er2 p q e x r (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hexA)
            · by_cases hrne : (av r).Nonempty
              · obtain ⟨cr, hcr⟩ := hrne
                obtain ⟨cp, hcp, hcpr⟩ := Finset.exists_mem_ne (by omega : 1 < (av p).card) cr
                exact twofree_add_two_tri_free S adj av hsym hle5 p r hpS hrS hpr cp cr hcp hcr (Or.inr hcpr)
                  (noK3_of_sub_nonadj _ adj hsym e x q
                    (hsub3_er2 p r e x q (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hexA)
              · rw [not_nonempty_iff_eq_empty] at hqne hrne
                obtain ⟨cx, hcx⟩ := hnoK3 x hxS q hqS r hrS hqx.symm hrx.symm hqr
                  (hadj_ne x hxS q hqS hqx.symm (by simp [hqe, hqx]))
                  (hadj_ne x hxS r hrS hrx.symm (by simp [hre, hrx]))
                  (hadj_ne q hqS r hrS hqr (by simp [hqx, hqe, hrx, hre]))
                rw [hqne, hrne, union_empty, union_empty] at hcx
                obtain ⟨ce, hce⟩ := hnoK3 e heS q hqS r hrS hqe.symm hre.symm hqr
                  (hadj_ne e heS q hqS hqe.symm (by simp [hqx, hqe]))
                  (hadj_ne e heS r hrS hre.symm (by simp [hrx, hre]))
                  (hadj_ne q hqS r hrS hqr (by simp [hqx, hqe, hrx, hre]))
                rw [hqne, hrne, union_empty, union_empty] at hce
                have hcxe : cx = ce := Finset.card_le_one_iff.mp hQbad (mem_biUnion.mpr ⟨x, by simp, hcx⟩) (mem_biUnion.mpr ⟨e, by simp, hce⟩)
                obtain ⟨cp, hcp, hcpx⟩ := Finset.exists_mem_ne (by omega : 1 < (av p).card) cx
                exact twofree_add_three S adj av hsym hle5 x e p hxS heS hpS hex.symm hpx.symm hpe.symm cx ce cp hcx hce hcp
                  (Or.inl (fun h => hexA (hsym _ _ h))) (Or.inr hcpx.symm) (Or.inr (hcxe ▸ hcpx.symm))
          by_cases hQ1 : (({x, e, z, w} : Finset α).biUnion av).card ≤ 1
          · exact htry_drop y z w (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
              hxy.symm hxz.symm hxw.symm hey'.symm hez'.symm hew'.symm hyz hyw hzw hQ1
          · by_cases hQ2 : (({x, e, y, w} : Finset α).biUnion av).card ≤ 1
            · exact htry_drop z y w (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                hxz.symm hxy.symm hxw.symm hez'.symm hey'.symm hew'.symm hyz.symm hzw hyw hQ2
            · by_cases hQ3 : (({x, e, y, z} : Finset α).biUnion av).card ≤ 1
              · exact htry_drop w y z (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                  hxw.symm hxy.symm hxz.symm hew'.symm hey'.symm hez'.symm hyw.symm hzw.symm hyz hQ3
              · have htry_T : ∀ p q r : α, S = {x, e, p, q, r} →
                    p ≠ x → q ≠ x → r ≠ x → p ≠ e → q ≠ e → r ≠ e → p ≠ q → p ≠ r → q ≠ r →
                    ({x, e, p} : Finset α).biUnion av = ∅ → TwoFreeCol S adj av := by
                  intro p q r hS'' hpx hqx hrx hpe hqe hre hpq hpr hqr hTe
                  have hpS : p ∈ S := by rw [hS'']; simp
                  have hqS : q ∈ S := by rw [hS'']; simp
                  have hrS : r ∈ S := by rw [hS'']; simp
                  have havx : av x = ∅ := Finset.subset_empty.mp (hTe ▸ subset_biUnion_of_mem av (by simp))
                  have have' : av e = ∅ := Finset.subset_empty.mp (hTe ▸ subset_biUnion_of_mem av (by simp))
                  have havp : av p = ∅ := Finset.subset_empty.mp (hTe ▸ subset_biUnion_of_mem av (by simp))
                  obtain ⟨cq, hcq⟩ := hnoK3 x hxS p hpS q hqS hpx.symm hqx.symm hpq
                    (hadj_ne x hxS p hpS hpx.symm (by simp [hpe, hpx]))
                    (hadj_ne x hxS q hqS hqx.symm (by simp [hqe, hqx]))
                    (hadj_ne p hpS q hqS hpq (by simp [hpx, hpe, hqx, hqe]))
                  rw [havx, havp, empty_union, empty_union] at hcq
                  obtain ⟨cr, hcr⟩ := hnoK3 x hxS p hpS r hrS hpx.symm hrx.symm hpr
                    (hadj_ne x hxS p hpS hpx.symm (by simp [hpe, hpx]))
                    (hadj_ne x hxS r hrS hrx.symm (by simp [hre, hrx]))
                    (hadj_ne p hpS r hrS hpr (by simp [hpx, hpe, hrx, hre]))
                  rw [havx, havp, empty_union, empty_union] at hcr
                  have hUqr : av q ∪ av r = S.biUnion av := by rw [hS'']; ext col; simp [havx, have', havp]
                  have hqr2 : 2 ≤ (av q ∪ av r).card := by rw [hUqr]; omega
                  obtain ⟨c', hc', hc'q⟩ := Finset.exists_mem_ne (by omega : 1 < (av q ∪ av r).card) cq
                  rcases mem_union.mp hc' with hc'q' | hc'r
                  · by_cases hcrq : cr = cq
                    · exact twofree_add_two_tri_free S adj av hsym hle5 q r hqS hrS hqr c' cr hc'q' hcr (Or.inr (hcrq ▸ hc'q))
                        (noK3_of_sub_nonadj _ adj hsym e x p (hsub3_er2 q r e x p (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hexA)
                    · exact twofree_add_two_tri_free S adj av hsym hle5 q r hqS hrS hqr cq cr hcq hcr (Or.inr (Ne.symm hcrq))
                        (noK3_of_sub_nonadj _ adj hsym e x p (hsub3_er2 q r e x p (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hexA)
                  · exact twofree_add_two_tri_free S adj av hsym hle5 q r hqS hrS hqr cq c' hcq hc'r (Or.inr hc'q.symm)
                      (noK3_of_sub_nonadj _ adj hsym e x p (hsub3_er2 q r e x p (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hexA)
                by_cases hT1 : ({x, e, y} : Finset α).biUnion av = ∅
                · exact htry_T y z w (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                    hxy.symm hxz.symm hxw.symm hey'.symm hez'.symm hew'.symm hyz hyw hzw hT1
                · by_cases hT2 : ({x, e, z} : Finset α).biUnion av = ∅
                  · exact htry_T z y w (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                      hxz.symm hxy.symm hxw.symm hez'.symm hey'.symm hew'.symm hyz.symm hzw hyw hT2
                  · by_cases hT3 : ({x, e, w} : Finset α).biUnion av = ∅
                    · exact htry_T w y z (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                        hxw.symm hxy.symm hxz.symm hew'.symm hey'.symm hez'.symm hyw.symm hzw.symm hyz hT3
                    · obtain ⟨u, hu, v, hv, t, ht, huv, hut, hvt, cu, hcu, cv, hcv, ct, hct, hcuv, hcut, hcvt⟩ :=
                        hall3_of_card5 S av hS5
                          (fun T hTS hT3' => by
                            by_cases hxeT : x ∈ T ∧ e ∈ T
                            · have hrem1 : ((T.erase x).erase e).card = 1 := by
                                rw [card_erase_of_mem (mem_erase.mpr ⟨hex, hxeT.2⟩), card_erase_of_mem hxeT.1, hT3']
                              obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hrem1
                              have hpE : p ∈ (T.erase x).erase e := hp.symm ▸ mem_singleton_self p
                              have hpT : p ∈ T := (mem_erase.mp (mem_erase.mp hpE).2).2
                              have hpe : p ≠ e := (mem_erase.mp hpE).1
                              have hpx : p ≠ x := (mem_erase.mp (mem_erase.mp hpE).2).1
                              have hTeq : T = {x, e, p} := by
                                rw [← insert_erase hxeT.1, ← insert_erase (mem_erase.mpr ⟨hex, hxeT.2⟩), hp]
                              have hpS := hTS hpT; rw [hS'] at hpS; simp only [mem_insert, mem_singleton] at hpS
                              rcases hpS with rfl|rfl|rfl|rfl|rfl
                              · exact absurd rfl hpx
                              · exact Finset.nonempty_iff_ne_empty.mpr (hTeq ▸ hT1)
                              · exact Finset.nonempty_iff_ne_empty.mpr (hTeq ▸ hT2)
                              · exact Finset.nonempty_iff_ne_empty.mpr (hTeq ▸ hT3)
                              · exact absurd rfl hpe
                            · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT3'
                              have hne := hnoK3 p (hTS (by simp)) q (hTS (by simp)) r (hTS (by simp)) hpq hpr hqr
                                (hadj_ne p (hTS (by simp)) q (hTS (by simp)) hpq (by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact hxeT ⟨by simp, by simp⟩))
                                (hadj_ne p (hTS (by simp)) r (hTS (by simp)) hpr (by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact hxeT ⟨by simp, by simp⟩))
                                (hadj_ne q (hTS (by simp)) r (hTS (by simp)) hqr (by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact hxeT ⟨by simp, by simp⟩))
                              simpa [or_assoc] using hne)
                          (fun Q' hQS hQ'4 => by
                            have hsd : (S \ Q').card = 1 := by
                              have hsp := card_sdiff_add_card_inter S Q'; rw [Finset.inter_eq_right.mpr hQS, hS5, hQ'4] at hsp; omega
                            obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hsd
                            have hu0S : u0 ∈ S := (mem_sdiff.mp (hu0.symm ▸ mem_singleton_self u0)).1
                            have hQ'eq : Q' = S.erase u0 := by
                              ext k; simp only [mem_erase]
                              constructor
                              · intro hk; refine ⟨fun h => (mem_sdiff.mp (hu0.symm ▸ mem_singleton_self u0)).2 (h ▸ hk), hQS hk⟩
                              · rintro ⟨hku, hkS⟩; by_contra hkQ
                                exact hku (mem_singleton.mp (hu0 ▸ mem_sdiff.mpr ⟨hkS, hkQ⟩))
                            rw [hS'] at hu0S; simp only [mem_insert, mem_singleton] at hu0S
                            rcases hu0S with rfl|rfl|rfl|rfl|rfl
                            · have hQ'e : Q' = {e, y, z, w} := by
                                rw [hQ'eq, hS']; ext k; simp only [mem_erase, mem_insert, mem_singleton]
                                constructor
                                · rintro ⟨hkx, rfl|rfl|rfl|rfl|rfl⟩; exact absurd rfl hkx; all_goals simp
                                · rintro (rfl|rfl|rfl|rfl)
                                  · exact ⟨hex, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
                                  · exact ⟨hxy.symm, Or.inr (Or.inl rfl)⟩
                                  · exact ⟨hxz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
                                  · exact ⟨hxw.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
                              have h2 := hnoK4 e heS y hyS z hzS w hwS hey' hez' hew' hyz hyw hzw
                                hey hez hew (hQadj y hyQ z hzQ hyz) (hQadj y hyQ w hwQ hyw) (hQadj z hzQ w hwQ hzw)
                              have heq : av e ∪ av y ∪ av z ∪ av w = Q'.biUnion av := by rw [hQ'e]; ext col; simp
                              exact heq ▸ h2
                            · have hQ'e : Q' = {x, e, z, w} := by
                                rw [hQ'eq, hS']; ext k; simp only [mem_erase, mem_insert, mem_singleton]
                                constructor
                                · rintro ⟨hky, rfl|rfl|rfl|rfl|rfl⟩; simp; exact absurd rfl hky; all_goals simp
                                · rintro (rfl|rfl|rfl|rfl)
                                  · exact ⟨hxy, Or.inl rfl⟩
                                  · exact ⟨hey', Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
                                  · exact ⟨hyz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
                                  · exact ⟨hyw.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
                              rw [hQ'e]; omega
                            · have hQ'e : Q' = {x, e, y, w} := by
                                rw [hQ'eq, hS']; ext k; simp only [mem_erase, mem_insert, mem_singleton]
                                constructor
                                · rintro ⟨hkz, rfl|rfl|rfl|rfl|rfl⟩; simp; simp; exact absurd rfl hkz; all_goals simp
                                · rintro (rfl|rfl|rfl|rfl)
                                  · exact ⟨hxz, Or.inl rfl⟩
                                  · exact ⟨hez', Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
                                  · exact ⟨hyz, Or.inr (Or.inl rfl)⟩
                                  · exact ⟨hzw.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
                              rw [hQ'e]; omega
                            · have hQ'e : Q' = {x, e, y, z} := by
                                rw [hQ'eq, hS']; ext k; simp only [mem_erase, mem_insert, mem_singleton]
                                constructor
                                · rintro ⟨hkw, rfl|rfl|rfl|rfl|rfl⟩; simp; simp; simp; exact absurd rfl hkw; simp
                                · rintro (rfl|rfl|rfl|rfl)
                                  · exact ⟨hxw, Or.inl rfl⟩
                                  · exact ⟨hew', Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
                                  · exact ⟨hyw, Or.inr (Or.inl rfl)⟩
                                  · exact ⟨hzw, Or.inr (Or.inr (Or.inl rfl))⟩
                              rw [hQ'e]; omega
                            · have hQ'e : Q' = {x, y, z, w} := by
                                rw [hQ'eq, hS']; ext k; simp only [mem_erase, mem_insert, mem_singleton]
                                constructor
                                · rintro ⟨hke, rfl|rfl|rfl|rfl|rfl⟩; simp; simp; simp; simp; exact absurd rfl hke
                                · rintro (rfl|rfl|rfl|rfl)
                                  · exact ⟨hex.symm, Or.inl rfl⟩
                                  · exact ⟨hey'.symm, Or.inr (Or.inl rfl)⟩
                                  · exact ⟨hez'.symm, Or.inr (Or.inr (Or.inl rfl))⟩
                                  · exact ⟨hew'.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
                              have h2 := hnoK4 x hxS y hyS z hzS w hwS hxy hxz hxw hyz hyw hzw
                                (hQadj x hxQ y hyQ hxy) (hQadj x hxQ z hzQ hxz) (hQadj x hxQ w hwQ hxw)
                                (hQadj y hyQ z hzQ hyz) (hQadj y hyQ w hwQ hyw) (hQadj z hzQ w hwQ hzw)
                              have heq : av x ∪ av y ∪ av z ∪ av w = Q'.biUnion av := by rw [hQ'e]; ext col; simp
                              exact heq ▸ h2)
                          hU3
                      exact twofree_add_three S adj av hsym hle5 u v t hu hv ht huv hut hvt cu cv ct hcu hcv hct
                        (Or.inr hcuv) (Or.inr hcut) (Or.inr hcvt)
      have hnn1 : NonN.card ≤ 1 := by omega
      by_cases hea' : adj e a
      · by_cases heb' : adj e b
        · by_cases hec' : adj e c
          · exact hsolve_k5e d a b c (by simp only [Q]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp))
              had.symm hbd.symm hcd.symm hab hac hbc hea' heb' hec'
          · have hed' : adj e d := by
              by_contra hn
              have h2 : ({c, d} : Finset α) ⊆ NonN := insert_subset (mem_filter.mpr ⟨by simp [Q], hec'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [Q], hn⟩))
              have := card_le_card h2; rw [card_pair hcd] at this; omega
            exact hsolve_k5e c a b d (by simp only [Q]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp))
              hac.symm hbc.symm hcd hab had hbd hea' heb' hed'
        · have hec' : adj e c := by
            by_contra hn
            have h2 : ({b, c} : Finset α) ⊆ NonN := insert_subset (mem_filter.mpr ⟨by simp [Q], heb'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [Q], hn⟩))
            have := card_le_card h2; rw [card_pair hbc] at this; omega
          have hed' : adj e d := by
            by_contra hn
            have h2 : ({b, d} : Finset α) ⊆ NonN := insert_subset (mem_filter.mpr ⟨by simp [Q], heb'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [Q], hn⟩))
            have := card_le_card h2; rw [card_pair hbd] at this; omega
          exact hsolve_k5e b a c d (by simp only [Q]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp))
            hab.symm hbc hbd hac had hcd hea' hec' hed'
      · have heb' : adj e b := by
          by_contra hn
          have h2 : ({a, b} : Finset α) ⊆ NonN := insert_subset (mem_filter.mpr ⟨by simp [Q], hea'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [Q], hn⟩))
          have := card_le_card h2; rw [card_pair hab] at this; omega
        have hec' : adj e c := by
          by_contra hn
          have h2 : ({a, c} : Finset α) ⊆ NonN := insert_subset (mem_filter.mpr ⟨by simp [Q], hea'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [Q], hn⟩))
          have := card_le_card h2; rw [card_pair hac] at this; omega
        have hed' : adj e d := by
          by_contra hn
          have h2 : ({a, d} : Finset α) ⊆ NonN := insert_subset (mem_filter.mpr ⟨by simp [Q], hea'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [Q], hn⟩))
          have := card_le_card h2; rw [card_pair had] at this; omega
        exact hsolve_k5e a b c d rfl hab hac had hbc hbd hcd heb' hec' hed'
  -- Subcase 2B: S has NO K4
  push Not at hexK4
  have hnoK4' : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      adj a b → adj a c → adj a d → adj b c → adj b d → adj c d → False :=
    fun a ha b hb c hc d hd hab hac had hbc hbd hcd h1 h2 h3 h4 h5 h6 =>
      hexK4 a ha b hb c hc d hd hab hac had hbc hbd hcd h1 h2 h3 h4 h5 h6
  have hnoK3_er1 : ∀ x p1 p2 p3 p4 : α, S = {x, p1, p2, p3, p4} →
      ¬ (adj p1 p2 ∧ adj p1 p3 ∧ adj p2 p3) →
      ¬ (adj p1 p2 ∧ adj p1 p4 ∧ adj p2 p4) →
      ¬ (adj p1 p3 ∧ adj p1 p4 ∧ adj p3 p4) →
      ¬ (adj p2 p3 ∧ adj p2 p4 ∧ adj p3 p4) →
      ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, ∀ w ∈ S.erase x,
        u ≠ v → u ≠ w → v ≠ w → adj u v → adj u w → adj v w → False := by
    intro x p1 p2 p3 p4 hS' ht1 ht2 ht3 ht4 u hu v hv w hw huv huw hvw h1 h2 h3
    have htri : ∀ a b c : α, ¬ (adj a b ∧ adj a c ∧ adj b c) →
        ({u, v, w} : Finset α) ⊆ {a, b, c} → False := by
      intro a b c hnt hsub
      have hu' : u ∈ ({a, b, c} : Finset α) := hsub (by simp)
      have hv' : v ∈ ({a, b, c} : Finset α) := hsub (by simp)
      have hw' : w ∈ ({a, b, c} : Finset α) := hsub (by simp)
      simp only [mem_insert, mem_singleton] at hu' hv' hw'
      rcases hu' with rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl <;> rcases hw' with rfl|rfl|rfl <;>
        first | exact huv rfl | exact huw rfl | exact hvw rfl
              | exact hnt ⟨h1, h2, h3⟩ | exact hnt ⟨h2, h1, hsym _ _ h3⟩
              | exact hnt ⟨hsym _ _ h1, h3, h2⟩ | exact hnt ⟨h3, hsym _ _ h1, hsym _ _ h2⟩
              | exact hnt ⟨hsym _ _ h2, hsym _ _ h3, h1⟩ | exact hnt ⟨hsym _ _ h3, hsym _ _ h2, hsym _ _ h1⟩
    have hsub4 : ({u, v, w} : Finset α) ⊆ {p1, p2, p3, p4} := fun t ht => by
      have htE : t ∈ S.erase x := by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl|rfl|rfl <;> assumption
      have htS := (mem_erase.mp htE).2; rw [hS'] at htS; simp only [mem_insert, mem_singleton] at htS ⊢
      rcases htS with rfl|h|h|h|h
      · exact absurd rfl (mem_erase.mp htE).1
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    by_cases hs1 : ({u, v, w} : Finset α) ⊆ {p1, p2, p3}
    · exact htri p1 p2 p3 ht1 hs1
    · by_cases hs2 : ({u, v, w} : Finset α) ⊆ {p1, p2, p4}
      · exact htri p1 p2 p4 ht2 hs2
      · by_cases hs3 : ({u, v, w} : Finset α) ⊆ {p1, p3, p4}
        · exact htri p1 p3 p4 ht3 hs3
        · by_cases hs4 : ({u, v, w} : Finset α) ⊆ {p2, p3, p4}
          · exact htri p2 p3 p4 ht4 hs4
          · rw [Finset.not_subset] at hs1 hs2 hs3 hs4
            obtain ⟨a1, ha1, hna1⟩ := hs1; obtain ⟨a2, ha2, hna2⟩ := hs2
            obtain ⟨a3, ha3, hna3⟩ := hs3; obtain ⟨a4, ha4, hna4⟩ := hs4
            have ha1_eq : a1 = p4 := by
              have h := hsub4 ha1; simp only [mem_insert, mem_singleton] at h hna1
              rcases h with rfl|rfl|rfl|rfl
              · exact absurd (Or.inl rfl) hna1
              · exact absurd (Or.inr (Or.inl rfl)) hna1
              · exact absurd (Or.inr (Or.inr rfl)) hna1
              · rfl
            have ha2_eq : a2 = p3 := by
              have h := hsub4 ha2; simp only [mem_insert, mem_singleton] at h hna2
              rcases h with rfl|rfl|rfl|rfl
              · exact absurd (Or.inl rfl) hna2
              · exact absurd (Or.inr (Or.inl rfl)) hna2
              · rfl
              · exact absurd (Or.inr (Or.inr rfl)) hna2
            have ha3_eq : a3 = p2 := by
              have h := hsub4 ha3; simp only [mem_insert, mem_singleton] at h hna3
              rcases h with rfl|rfl|rfl|rfl
              · exact absurd (Or.inl rfl) hna3
              · rfl
              · exact absurd (Or.inr (Or.inl rfl)) hna3
              · exact absurd (Or.inr (Or.inr rfl)) hna3
            have ha4_eq : a4 = p1 := by
              have h := hsub4 ha4; simp only [mem_insert, mem_singleton] at h hna4
              rcases h with rfl|rfl|rfl|rfl
              · rfl
              · exact absurd (Or.inl rfl) hna4
              · exact absurd (Or.inr (Or.inl rfl)) hna4
              · exact absurd (Or.inr (Or.inr rfl)) hna4
            have h12 : a1 ≠ a2 := fun h => hna1 (by rw [h, ha2_eq]; simp)
            have h13 : a1 ≠ a3 := fun h => hna1 (by rw [h, ha3_eq]; simp)
            have h14 : a1 ≠ a4 := fun h => hna1 (by rw [h, ha4_eq]; simp)
            have h23 : a2 ≠ a3 := fun h => hna2 (by rw [h, ha3_eq]; simp)
            have h24 : a2 ≠ a4 := fun h => hna2 (by rw [h, ha4_eq]; simp)
            have h34 : a3 ≠ a4 := fun h => hna3 (by rw [h, ha4_eq]; simp)
            have hle3 : ({a1, a2, a3, a4} : Finset α).card ≤ ({u, v, w} : Finset α).card :=
              card_le_card (insert_subset ha1 (insert_subset ha2 (insert_subset ha3 (singleton_subset_iff.mpr ha4))))
            have hc4 : ({a1, a2, a3, a4} : Finset α).card = 4 := by
              rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
            have hc3 : ({u, v, w} : Finset α).card = 3 := by
              rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw]
            omega
  -- Subcase 2B1: S has two K3s sharing an edge
  by_cases hexShare : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj a c ∧ adj b c ∧ adj b d ∧ adj c d
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
      habA, hacA, hbcA, hbdA, hcdA⟩ := hexShare
    have hnad : ¬ adj a d := fun h => hnoK4' a ha b hb c hc d hd hab hac had hbc hbd hcd habA hacA h hbcA hbdA hcdA
    let Q4 : Finset α := {a, b, c, d}
    have hQ4sub : Q4 ⊆ S := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    have hQ4c : Q4.card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    have hsd1 : (S \ Q4).card = 1 := by
      have hsp := card_sdiff_add_card_inter S Q4; rw [Finset.inter_eq_right.mpr hQ4sub, hS5, hQ4c] at hsp; omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsd1
    obtain ⟨heS, heQ⟩ := mem_sdiff.mp (he_eq.symm ▸ mem_singleton_self e)
    have hea : e ≠ a := fun h => heQ (h ▸ by simp [Q4])
    have heb : e ≠ b := fun h => heQ (h ▸ by simp [Q4])
    have hec : e ≠ c := fun h => heQ (h ▸ by simp [Q4])
    have hed : e ≠ d := fun h => heQ (h ▸ by simp [Q4])
    have hSeq : S = {a, b, c, d, e} := by
      have hsub5 : ({a, b, c, d, e} : Finset α) ⊆ S :=
        insert_subset ha (insert_subset hb (insert_subset hc (insert_subset hd (singleton_subset_iff.mpr heS))))
      have hc5 : ({a, b, c, d, e} : Finset α).card = 5 := by
        rw [card_insert_of_notMem (by simp [hab, hac, had, hea.symm]),
            card_insert_of_notMem (by simp [hbc, hbd, heb.symm]),
            card_insert_of_notMem (by simp [hcd, hec.symm]), card_pair hed.symm]
      exact (eq_of_subset_of_card_le hsub5 (by omega)).symm
    have hhub : ∀ x y : α, x ∈ S → y ∈ S → x ≠ a → x ≠ d → x ≠ e → y ≠ a → y ≠ d → y ≠ e → x ≠ y →
        S = {a, x, y, d, e} → adj a x → adj a y → adj x y → adj x d → adj y d →
        (av x).Nonempty → TwoFreeCol S adj av := by
      intro x y hxS hyS hxa hxd hxe hya hyd hye hxy hS' hax hay hxyA hxdA hydA ⟨cx, hcx⟩
      by_cases haye : adj a e ∧ adj y e
      · have hnxe : ¬ adj x e := fun h => hnoK4' a ha x hxS y hyS e heS hxa.symm hya.symm hea.symm hxy hxe hye hax hay haye.1 hxyA h haye.2
        by_cases hye_n : (av y).Nonempty
        · obtain ⟨cy, hcy⟩ := hye_n
          refine twofree_add_one_tri_free S adj av hsym hle5 y hyS cy hcy
            (hnoK3_er1 y a x d e (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
              (fun h => hnad h.2.1) (fun h => hnxe h.2.2) (fun h => hnad h.1) (fun h => hnxe h.2.1))
        · rw [not_nonempty_iff_eq_empty] at hye_n
          by_cases hde : adj d e
          · obtain ⟨c0, hc0⟩ := hnoK3 y hyS d hd e heS hyd hye hed.symm hydA haye.2 hde
            rw [hye_n, empty_union] at hc0
            rcases mem_union.mp hc0 with hcd0 | hce0
            · by_cases hane : (av a).Nonempty
              · obtain ⟨ca, hca⟩ := hane
                exact twofree_add_two_tri_free S adj av hsym hle5 a d ha hd had ca c0 hca hcd0 (Or.inl hnad)
                  (noK3_of_sub_nonadj _ adj hsym x e y (hsub3_er2 a d x e y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnxe)
              · rw [not_nonempty_iff_eq_empty] at hane
                obtain ⟨ce, hce⟩ := hnoK3 a ha y hyS e heS hya.symm hea.symm hye hay haye.1 haye.2
                rw [hane, hye_n, empty_union, empty_union] at hce
                exact twofree_add_two_tri_free S adj av hsym hle5 x e hxS heS hxe cx ce hcx hce (Or.inl hnxe)
                  (noK3_of_sub_nonadj _ adj hsym a d y (hsub3_er2 x e a d y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnad)
            · exact twofree_add_two_tri_free S adj av hsym hle5 x e hxS heS hxe cx c0 hcx hce0 (Or.inl hnxe)
                (noK3_of_sub_nonadj _ adj hsym a d y (hsub3_er2 x e a d y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnad)
          · by_cases hene : (av e).Nonempty
            · obtain ⟨ce, hce⟩ := hene
              exact twofree_add_two_tri_free S adj av hsym hle5 x e hxS heS hxe cx ce hcx hce (Or.inl hnxe)
                (noK3_of_sub_nonadj _ adj hsym a d y (hsub3_er2 x e a d y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnad)
            · rw [not_nonempty_iff_eq_empty] at hene
              obtain ⟨ca, hca⟩ := hnoK3 a ha y hyS e heS hya.symm hea.symm hye hay haye.1 haye.2
              rw [hye_n, hene, union_empty, union_empty] at hca
              by_cases hdne : (av d).Nonempty
              · obtain ⟨cd, hcd0⟩ := hdne
                exact twofree_add_two_tri_free S adj av hsym hle5 a d ha hd had ca cd hca hcd0 (Or.inl hnad)
                  (noK3_of_sub_nonadj _ adj hsym x e y (hsub3_er2 a d x e y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnxe)
              · rw [not_nonempty_iff_eq_empty] at hdne
                by_cases hdiff : ∃ ca' ∈ av a, ∃ cx' ∈ av x, ca' ≠ cx'
                · obtain ⟨ca', hca', cx', hcx', hne'⟩ := hdiff
                  exact twofree_add_two_tri_free S adj av hsym hle5 a x ha hxS hxa.symm ca' cx' hca' hcx' (Or.inr hne')
                    (noK3_of_sub_nonadj _ adj hsym d e y (hsub3_er2 a x d e y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hde)
                · push Not at hdiff
                  have hava_eq : av a = {ca} := by
                    ext k; simp only [mem_singleton]; constructor
                    · intro hk; exact (hdiff k hk cx hcx).trans (hdiff ca hca cx hcx).symm
                    · rintro rfl; exact hca
                  have havx_eq : av x = {ca} := by
                    ext k; simp only [mem_singleton]; constructor
                    · intro hk; exact (hdiff ca hca k hk).symm
                    · intro hk; rw [hk, hdiff ca hca cx hcx]; exact hcx
                  exact absurd (hnoO1 y hyS a ha x hxS d hd e heS hya hxy.symm hyd hye hxa.symm had hea.symm hxd hxe hed.symm
                    (hsym _ _ hay) (hsym _ _ hxyA) hydA haye.2 hax haye.1 hxdA hde hnad hnxe hye_n hdne hene ca hava_eq havx_eq) id
      · by_cases hyde : adj y e ∧ adj d e
        · have hnxe : ¬ adj x e := fun h => hnoK4' x hxS y hyS d hd e heS hxy hxd hxe hyd hye hed.symm hxyA hxdA h hydA hyde.1 hyde.2
          have hnae : ¬ adj a e := fun h => haye ⟨h, hyde.1⟩
          obtain ⟨c0, hc0⟩ := hnoK3 y hyS d hd e heS hyd hye hed.symm hydA hyde.1 hyde.2
          simp only [mem_union] at hc0
          rcases hc0 with (h|h)|h
          · refine twofree_add_one_tri_free S adj av hsym hle5 y hyS c0 h
              (hnoK3_er1 y a x d e (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                (fun h' => hnad h'.2.1) (fun h' => hnxe h'.2.2) (fun h' => hnad h'.1) (fun h' => hnxe h'.2.1))
          · by_cases hane : (av a).Nonempty
            · obtain ⟨ca, hca⟩ := hane
              exact twofree_add_two_tri_free S adj av hsym hle5 a d ha hd had ca c0 hca h (Or.inl hnad)
                (noK3_of_sub_nonadj _ adj hsym x e y (hsub3_er2 a d x e y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnxe)
            · by_cases hcxd : cx = c0
              · by_cases hyne' : (av y).Nonempty
                · obtain ⟨cy, hcy⟩ := hyne'
                  refine twofree_add_one_tri_free S adj av hsym hle5 y hyS cy hcy
                    (hnoK3_er1 y a x d e (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                      (fun h' => hnad h'.2.1) (fun h' => hnxe h'.2.2) (fun h' => hnad h'.1) (fun h' => hnxe h'.2.1))
                · by_cases hene' : (av e).Nonempty
                  · obtain ⟨ce, hce⟩ := hene'
                    exact twofree_add_two_tri_free S adj av hsym hle5 x e hxS heS hxe cx ce hcx hce (Or.inl hnxe)
                      (noK3_of_sub_nonadj _ adj hsym a d y (hsub3_er2 x e a d y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnad)
                  · rw [not_nonempty_iff_eq_empty] at hane hyne' hene'
                    by_cases hdiff : ∃ cx' ∈ av x, ∃ cd' ∈ av d, cx' ≠ cd'
                    · obtain ⟨cx', hcx', cd', hcd', hne'⟩ := hdiff
                      exact twofree_add_two_tri_free S adj av hsym hle5 x d hxS hd hxd cx' cd' hcx' hcd' (Or.inr hne')
                        (noK3_of_sub_nonadj _ adj hsym a e y (hsub3_er2 x d a e y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnae)
                    · push Not at hdiff
                      have havx_eq : av x = {cx} := by
                        ext k; simp only [mem_singleton]; constructor
                        · intro hk; exact (hdiff k hk c0 h).trans (hdiff cx hcx c0 h).symm
                        · rintro rfl; exact hcx
                      have havd_eq : av d = {cx} := by
                        ext k; simp only [mem_singleton]; constructor
                        · intro hk; exact (hdiff cx hcx k hk).symm
                        · rintro rfl; rw [hcxd]; exact h
                      exact absurd (hnoO1 y hyS x hxS d hd e heS a ha hxy.symm hyd hye hya hxd hxe hxa hed.symm had.symm hea
                        (hsym _ _ hxyA) hydA hyde.1 (hsym _ _ hay) hxdA (hsym _ _ hax) hyde.2
                        (fun h' => hnae (hsym _ _ h')) hnxe (fun h' => hnad (hsym _ _ h')) hyne' hene' hane cx havx_eq havd_eq) id
              · exact twofree_add_two_tri_free S adj av hsym hle5 x d hxS hd hxd cx c0 hcx h (Or.inr hcxd)
                  (noK3_of_sub_nonadj _ adj hsym a e y (hsub3_er2 x d a e y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnae)
          · exact twofree_add_two_tri_free S adj av hsym hle5 x e hxS heS hxe cx c0 hcx h (Or.inl hnxe)
              (noK3_of_sub_nonadj _ adj hsym a d y (hsub3_er2 x e a d y (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnad)
        · refine twofree_add_one_tri_free S adj av hsym hle5 x hxS cx hcx
            (hnoK3_er1 x a y d e (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
              (fun h => hnad h.2.1) (fun h => haye ⟨h.2.1, h.2.2⟩) (fun h => hnad h.1) (fun h => hyde ⟨h.2.1, h.2.2⟩))
    by_cases hbne : (av b).Nonempty
    · exact hhub b c hb hc hab.symm hbd heb.symm hac.symm hcd hec.symm hbc hSeq habA hacA hbcA hbdA hcdA hbne
    · by_cases hcne : (av c).Nonempty
      · exact hhub c b hc hb hac.symm hcd hec.symm hab.symm hbd heb.symm hbc.symm
          (by rw [hSeq]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
          hacA habA (hsym _ _ hbcA) hcdA hbdA hcne
      · rw [not_nonempty_iff_eq_empty] at hbne hcne
        obtain ⟨ca, hca⟩ := hnoK3 a ha b hb c hc hab hac hbc habA hacA hbcA
        rw [hbne, hcne, union_empty, union_empty] at hca
        obtain ⟨cd, hcd0⟩ := hnoK3 b hb c hc d hd hbc hbd hcd hbcA hbdA hcdA
        rw [hbne, hcne, empty_union, empty_union] at hcd0
        by_cases hbce : adj b e ∧ adj c e
        · have hnae : ¬ adj a e := fun h => hnoK4' a ha b hb c hc e heS hab hac hea.symm hbc heb.symm hec.symm habA hacA h hbcA hbce.1 hbce.2
          have hnde : ¬ adj d e := fun h => hnoK4' b hb c hc d hd e heS hbc hbd heb.symm hcd hec.symm hed.symm hbcA hbdA hbce.1 hcdA hbce.2 h
          obtain ⟨ce, hce⟩ := hnoK3 b hb c hc e heS hbc heb.symm hec.symm hbcA hbce.1 hbce.2
          rw [hbne, hcne, empty_union, empty_union] at hce
          exact twofree_add_three S adj av hsym hle5 a d e ha hd heS had hea.symm hed.symm ca cd ce hca hcd0 hce
            (Or.inl hnad) (Or.inl hnae) (Or.inl hnde)
        · exact twofree_add_two_tri_free S adj av hsym hle5 a d ha hd had ca cd hca hcd0 (Or.inl hnad)
            (fun u hu v hv w hw huv huw hvw h1 h2 h3 => by
              have hsub : (S.erase a).erase d ⊆ {b, c, e} := hsub3_er2 a d b c e (by rw [hSeq]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
              have hu' := hsub hu; have hv' := hsub hv; have hw' := hsub hw
              simp only [mem_insert, mem_singleton] at hu' hv' hw'
              rcases hu' with rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl <;> rcases hw' with rfl|rfl|rfl <;>
                first | exact huv rfl | exact huw rfl | exact hvw rfl
                      | exact hbce ⟨h2, h3⟩ | exact hbce ⟨h3, h2⟩ | exact hbce ⟨h1, hsym _ _ h3⟩
                      | exact hbce ⟨hsym _ _ h3, h1⟩ | exact hbce ⟨hsym _ _ h1, hsym _ _ h2⟩ | exact hbce ⟨hsym _ _ h2, hsym _ _ h1⟩)
  -- Subcase 2B2: NO K4 AND NO two K3s sharing an edge
  push Not at hexShare
  have hnoShare : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      adj a b → adj a c → adj b c → adj b d → adj c d → False :=
    fun a ha b hb c hc d hd hab hac had hbc hbd hcd h1 h2 h3 h4 h5 =>
      hexShare a ha b hb c hc d hd hab hac had hbc hbd hcd h1 h2 h3 h4 h5
  by_cases hexK3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj a b ∧ adj a c ∧ adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, habA, hacA, hbcA⟩ := hexK3
    have hsolve_k3 : ∀ x y z : α, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
        adj x y → adj x z → adj y z → (av x).Nonempty → TwoFreeCol S adj av := by
      intro x y z hx hy hz hxy hxz hyz hxyA hxzA hyzA ⟨cx, hcx⟩
      by_cases hrem : ∃ p ∈ S.erase x, ∃ q ∈ S.erase x, ∃ r ∈ S.erase x,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ adj p q ∧ adj p r ∧ adj q r
      · obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, hpqA, hprA, hqrA⟩ := hrem
        have hsd2 : (S \ {x, y, z}).card = 2 := by
          have hsub : ({x, y, z} : Finset α) ⊆ S := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
          have hc3 : ({x, y, z} : Finset α).card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
          have hsp := card_sdiff_add_card_inter S {x, y, z}; rw [Finset.inter_eq_right.mpr hsub, hS5, hc3] at hsp; omega
        obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hsd2
        have hd_sd : d ∈ S \ {x, y, z} := hde_eq.symm ▸ by simp
        have he_sd : e ∈ S \ {x, y, z} := hde_eq.symm ▸ by simp
        obtain ⟨hdS, hd3⟩ := mem_sdiff.mp hd_sd; obtain ⟨heS, he3⟩ := mem_sdiff.mp he_sd
        have hdx : d ≠ x := fun h => hd3 (h ▸ by simp); have hdy : d ≠ y := fun h => hd3 (h ▸ by simp); have hdz : d ≠ z := fun h => hd3 (h ▸ by simp)
        have hex : e ≠ x := fun h => he3 (h ▸ by simp); have hey : e ≠ y := fun h => he3 (h ▸ by simp); have hez : e ≠ z := fun h => he3 (h ▸ by simp)
        have hS' : S = {x, y, z, d, e} := by
          have hsub : ({x, y, z, d, e} : Finset α) ⊆ S :=
            insert_subset hx (insert_subset hy (insert_subset hz (insert_subset hdS (singleton_subset_iff.mpr heS))))
          have hc : ({x, y, z, d, e} : Finset α).card = 5 := by
            rw [card_insert_of_notMem (by simp [hxy, hxz, hdx.symm, hex.symm]),
                card_insert_of_notMem (by simp [hyz, hdy.symm, hey.symm]),
                card_insert_of_notMem (by simp [hdz.symm, hez.symm]), card_pair hde]
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        have hbow : ∀ u v : α, u ∈ S → v ∈ S → u ≠ x → v ≠ x → u ≠ v → u ≠ d → u ≠ e → v ≠ d → v ≠ e →
            S = {x, u, v, d, e} → adj x u → adj x v → adj u v → adj u d → adj u e → adj d e →
            TwoFreeCol S adj av := by
          intro u v hu hv hux hvx huv hud hue hvd hve hS'' hxu hxv huvA hudA hueA hdeA
          have hnxd1 : ¬ adj x d := fun h => hnoShare v hv x hx u hu d hdS hvx huv.symm hvd hux.symm hdx.symm hud (hsym _ _ hxv) (hsym _ _ huvA) hxu h hudA
          have hnxe1 : ¬ adj x e := fun h => hnoShare v hv x hx u hu e heS hvx huv.symm hve hux.symm hex.symm hue (hsym _ _ hxv) (hsym _ _ huvA) hxu h hueA
          have hnvd1 : ¬ adj v d := fun h => hnoShare x hx u hu v hv d hdS hux.symm hvx.symm hdx.symm huv hud hvd hxu hxv huvA hudA h
          have hnve1 : ¬ adj v e := fun h => hnoShare x hx u hu v hv e heS hux.symm hvx.symm hex.symm huv hue hve hxu hxv huvA hueA h
          obtain ⟨c0, hc0⟩ := hnoK3 u hu d hdS e heS hud hue hde hudA hueA hdeA
          simp only [mem_union] at hc0
          rcases hc0 with (h|h)|h
          · refine twofree_add_one_tri_free S adj av hsym hle5 u hu c0 h
              (hnoK3_er1 u x v d e (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
                (fun h' => hnxd1 h'.2.1) (fun h' => hnxe1 h'.2.1) (fun h' => hnxd1 h'.1) (fun h' => hnvd1 h'.1))
          · exact twofree_add_two_tri_free S adj av hsym hle5 x d hx hdS hdx.symm cx c0 hcx h (Or.inl hnxd1)
              (noK3_of_sub_nonadj _ adj hsym v e u (hsub3_er2 x d v e u (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnve1)
          · exact twofree_add_two_tri_free S adj av hsym hle5 x e hx heS hex.symm cx c0 hcx h (Or.inl hnxe1)
              (noK3_of_sub_nonadj _ adj hsym v d u (hsub3_er2 x e v d u (by rw [hS'']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))) hnvd1)
        have hpyz : ¬ (adj y d ∧ adj z d) := fun h => hnoShare x hx y hy z hz d hdS hxy hxz hdx.symm hyz hdy.symm hdz.symm hxyA hxzA hyzA h.1 h.2
        have hpye : ¬ (adj y e ∧ adj z e) := fun h => hnoShare x hx y hy z hz e heS hxy hxz hex.symm hyz hey.symm hez.symm hxyA hxzA hyzA h.1 h.2
        by_cases hyde : adj y d ∧ adj y e ∧ adj d e
        · exact hbow y z hy hz hxy.symm hxz.symm hyz hdy.symm hey.symm hdz.symm hez.symm hS' hxyA hxzA hyzA hyde.1 hyde.2.1 hyde.2.2
        · by_cases hzde : adj z d ∧ adj z e ∧ adj d e
          · exact hbow z y hz hy hxz.symm hxy.symm hyz.symm hdz.symm hez.symm hdy.symm hey.symm
              (by rw [hS']; ext t; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp))
              hxzA hxyA (hsym _ _ hyzA) hzde.1 hzde.2.1 hzde.2.2
          · exact absurd (hnoK3_er1 x y z d e hS' (fun h => hpyz ⟨h.2.1, h.2.2⟩) (fun h => hpye ⟨h.2.1, h.2.2⟩) hyde hzde
              p hp q hq r hr hpq hpr hqr hpqA hprA hqrA) id
      · push Not at hrem
        exact twofree_add_one_tri_free S adj av hsym hle5 x hx cx hcx hrem
    obtain ⟨c0, hc0⟩ := hnoK3 a ha b hb c hc hab hac hbc habA hacA hbcA
    simp only [mem_union] at hc0
    rcases hc0 with (h|h)|h
    · exact hsolve_k3 a b c ha hb hc hab hac hbc habA hacA hbcA ⟨c0, h⟩
    · exact hsolve_k3 b a c hb ha hc hab.symm hbc hac (hsym _ _ habA) hbcA hacA ⟨c0, h⟩
    · exact hsolve_k3 c a b hc ha hb hac.symm hbc.symm hab (hsym _ _ hacA) (hsym _ _ hbcA) habA ⟨c0, h⟩
  -- Subcase 2B3: NO K3 at all!
  push Not at hexK3
  have hnoK3_all : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → adj a b → adj a c → adj b c → False :=
    fun a ha b hb c hc hab hac hbc h1 h2 h3 => hexK3 a ha b hb c hc hab hac hbc h1 h2 h3
  by_cases hav_ne : ∃ u ∈ S, (av u).Nonempty
  · obtain ⟨u, hu, ⟨cu, hcu⟩⟩ := hav_ne
    exact twofree_add_one_tri_free S adj av hsym hle5 u hu cu hcu
      (fun a ha b hb c hc => hnoK3_all a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
  · have hav0 : ∀ u ∈ S, av u = ∅ := fun u hu => not_nonempty_iff_eq_empty.mp (fun h => hav_ne ⟨u, hu, h⟩)
    by_cases hdeg1 : ∃ u ∈ S, (S.filter fun v => v ≠ u ∧ adj u v).card ≤ 1
    · obtain ⟨u, hu, hdu1⟩ := hdeg1
      obtain ⟨col, hok, hadj⟩ := twofree_tri_free_le4 (S.erase u).card (by rw [card_erase_of_mem hu, hS5])
        (S.erase u) adj (fun _ => ∅) hsym rfl
        (fun a ha b hb c hc => hnoK3_all a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2)
      let Nu := S.filter fun v => v ≠ u ∧ adj u v
      have hcu : ∃ c : Fin 8, (c = 6 ∨ c = 7) ∧ ∀ v ∈ Nu, col v ≠ c := by
        by_cases h0 : Nu = ∅
        · exact ⟨6, Or.inl rfl, fun v hv => absurd hv (h0 ▸ notMem_empty v)⟩
        · have hc1 : Nu.card = 1 := by
            change Nu.card ≤ 1 at hdu1; have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
          by_cases h6 : col w = 6
          · exact ⟨7, Or.inr rfl, fun v hv => by have hvw : v = w := mem_singleton.mp (hw ▸ hv); rw [hvw, h6]; decide⟩
          · exact ⟨6, Or.inl rfl, fun v hv => by have hvw : v = w := mem_singleton.mp (hw ▸ hv); rw [hvw]; exact h6⟩
      obtain ⟨c, hc67, hc_ok⟩ := hcu
      refine ⟨fun w => if w = u then c else col w, ?_, ?_⟩
      · intro w hw; dsimp only
        by_cases hwu : w = u
        · subst hwu; rw [if_pos rfl]; rcases hc67 with rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rw [if_neg hwu]; rcases hok w (mem_erase.mpr ⟨hwu, hw⟩) with h|h|⟨_, h', _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h' (notMem_empty _)
      · intro x hx y hy hxy h; dsimp only
        by_cases hxu : x = u
        · subst hxu; rw [if_pos rfl, if_neg hxy.symm]; exact (hc_ok y (mem_filter.mpr ⟨hy, hxy.symm, h⟩)).symm
        · by_cases hyu : y = u
          · subst hyu; rw [if_neg hxu, if_pos rfl]; exact hc_ok x (mem_filter.mpr ⟨hx, hxu, hsym _ _ h⟩)
          · rw [if_neg hxu, if_neg hyu]; exact hadj x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy h
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let Nu := S.filter fun v => v ≠ u ∧ adj u v
      have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, x ≠ y → ¬ adj x y := by
        intro x hx y hy hxy hadj
        exact hnoK3_all u hu x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
          (mem_filter.mp hx).2.1.symm (mem_filter.mp hy).2.1.symm hxy (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2 hadj
      have hdu2 : 2 ≤ Nu.card := by by_contra h; exact hdeg1 ⟨u, hu, by change Nu.card ≤ 1; omega⟩
      by_cases hdu3 : 3 ≤ Nu.card
      · refine twofree_bipartite S adj av Nu hNu_ind ?_
        intro x hx y hy hxy hadj
        obtain ⟨hxS, hxN⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyN⟩ := mem_sdiff.mp hy
        have hrem2 : (S \ Nu).card ≤ 2 := by
          have hsp := card_sdiff_add_card_inter S Nu; rw [Finset.inter_eq_right.mpr (filter_subset _ _), hS5] at hsp
          change (S \ Nu).card + Nu.card = 5 at hsp; omega
        have hu_rem : u ∈ S \ Nu := mem_sdiff.mpr ⟨hu, fun h => (mem_filter.mp h).2.1 rfl⟩
        have hor : x = u ∨ y = u := by
          by_contra hno; push Not at hno
          have hsub : ({u, x, y} : Finset α) ⊆ S \ Nu := insert_subset hu_rem (insert_subset hx (singleton_subset_iff.mpr hy))
          have hc3 : ({u, x, y} : Finset α).card = 3 := by rw [card_insert_of_notMem (by simp [hno.1.symm, hno.2.symm]), card_pair hxy]
          have := card_le_card hsub; omega
        rcases hor with rfl|rfl
        · exact hyN (mem_filter.mpr ⟨hyS, hxy.symm, hadj⟩)
        · exact hxN (mem_filter.mpr ⟨hxS, hxy, hsym _ _ hadj⟩)
      · have hdu2' : Nu.card = 2 := by omega
        obtain ⟨w1, w2, hw12, hNu_eq⟩ := Finset.card_eq_two.mp hdu2'
        have hw1N : w1 ∈ Nu := by rw [hNu_eq]; simp
        have hw2N : w2 ∈ Nu := by rw [hNu_eq]; simp
        obtain ⟨hw1S, hw1u, huw1⟩ := mem_filter.mp hw1N; obtain ⟨hw2S, hw2u, huw2⟩ := mem_filter.mp hw2N
        have hnw12 : ¬ adj w1 w2 := hNu_ind w1 hw1N w2 hw2N hw12
        have hrem2 : ((S \ Nu).erase u).card = 2 := by
          have hsp := card_sdiff_add_card_inter S Nu; rw [Finset.inter_eq_right.mpr (filter_subset _ _), hS5, hdu2'] at hsp
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu, fun h => (mem_filter.mp h).2.1 rfl⟩)]; omega
        obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hrem2
        have hxE : x ∈ (S \ Nu).erase u := hxy_eq.symm ▸ by simp
        have hyE : y ∈ (S \ Nu).erase u := hxy_eq.symm ▸ by simp
        obtain ⟨hxu, hxR⟩ := mem_erase.mp hxE; obtain ⟨hxS, hxN⟩ := mem_sdiff.mp hxR
        obtain ⟨hyu, hyR⟩ := mem_erase.mp hyE; obtain ⟨hyS, hyN⟩ := mem_sdiff.mp hyR
        have hnxu : ¬ adj u x := fun h => hxN (mem_filter.mpr ⟨hxS, hxu, h⟩)
        have hnyu : ¬ adj u y := fun h => hyN (mem_filter.mpr ⟨hyS, hyu, h⟩)
        have hxw1 : x ≠ w1 := fun h => hxN (h ▸ hw1N); have hxw2 : x ≠ w2 := fun h => hxN (h ▸ hw2N)
        have hyw1 : y ≠ w1 := fun h => hyN (h ▸ hw1N); have hyw2 : y ≠ w2 := fun h => hyN (h ▸ hw2N)
        have hS_all : S = {u, w1, w2, x, y} := by
          have hsub : ({u, w1, w2, x, y} : Finset α) ⊆ S :=
            insert_subset hu (insert_subset hw1S (insert_subset hw2S (insert_subset hxS (singleton_subset_iff.mpr hyS))))
          have hc : ({u, w1, w2, x, y} : Finset α).card = 5 := by
            rw [card_insert_of_notMem (by simp [hw1u.symm, hw2u.symm, hxu.symm, hyu.symm]),
                card_insert_of_notMem (by simp [hw12, hxw1.symm, hyw1.symm]),
                card_insert_of_notMem (by simp [hxw2.symm, hyw2.symm]), card_pair hxy]
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        by_cases hxyA : adj x y
        · have hx_nb : adj x w1 ∨ adj x w2 := by
            by_contra hno; push Not at hno
            have hsub : (S.filter fun v => v ≠ x ∧ adj x v) ⊆ {y} := by
              intro v hv; obtain ⟨hvS, hvx, hxv⟩ := mem_filter.mp hv
              rw [hS_all] at hvS; simp only [mem_insert, mem_singleton] at hvS ⊢
              rcases hvS with rfl|rfl|rfl|rfl|rfl
              · exact absurd (hsym _ _ hxv) hnxu
              · exact absurd hxv hno.1
              · exact absurd hxv hno.2
              · exact absurd rfl hvx
              · rfl
            exact hdeg1 ⟨x, hxS, le_trans (card_le_card hsub) (by simp)⟩
          have hy_nb : adj y w1 ∨ adj y w2 := by
            by_contra hno; push Not at hno
            have hsub : (S.filter fun v => v ≠ y ∧ adj y v) ⊆ {x} := by
              intro v hv; obtain ⟨hvS, hvy, hyv⟩ := mem_filter.mp hv
              rw [hS_all] at hvS; simp only [mem_insert, mem_singleton] at hvS ⊢
              rcases hvS with rfl|rfl|rfl|rfl|rfl
              · exact absurd (hsym _ _ hyv) hnyu
              · exact absurd hyv hno.1
              · exact absurd hyv hno.2
              · rfl
              · exact absurd rfl hvy
            exact hdeg1 ⟨y, hyS, le_trans (card_le_card hsub) (by simp)⟩
          rcases hx_nb with hxw1A | hxw2A
          · have hnyw1 : ¬ adj y w1 := fun h => hnoK3_all x hxS y hyS w1 hw1S hxy hxw1 hyw1 hxyA hxw1A h
            have hyw2A : adj y w2 := hy_nb.resolve_left hnyw1
            have hnxw2 : ¬ adj x w2 := fun h => hnoK3_all x hxS y hyS w2 hw2S hxy hxw2 hyw2 hxyA h hyw2A
            have hne := hnoC5 u hu w1 hw1S x hxS y hyS w2 hw2S
              hw1u.symm hxu.symm hyu.symm hw2u.symm hxw1.symm hyw1.symm hw12 hxy hxw2 hyw2
              huw1 (hsym _ _ hxw1A) hxyA hyw2A (hsym _ _ huw2)
              hnxu hnyu (fun h => hnyw1 (hsym _ _ h)) hnw12 hnxw2
            rw [hav0 u hu, hav0 w1 hw1S, hav0 x hxS, hav0 y hyS, hav0 w2 hw2S] at hne
            simp at hne
          · have hnyw2 : ¬ adj y w2 := fun h => hnoK3_all x hxS y hyS w2 hw2S hxy hxw2 hyw2 hxyA hxw2A h
            have hyw1A : adj y w1 := hy_nb.resolve_right hnyw2
            have hnxw1 : ¬ adj x w1 := fun h => hnoK3_all x hxS y hyS w1 hw1S hxy hxw1 hyw1 hxyA h hyw1A
            have hne := hnoC5 u hu w2 hw2S x hxS y hyS w1 hw1S
              hw2u.symm hxu.symm hyu.symm hw1u.symm hxw2.symm hyw2.symm hw12.symm hxy hxw1 hyw1
              huw2 (hsym _ _ hxw2A) hxyA hyw1A (hsym _ _ huw1)
              hnxu hnyu (fun h => hnyw2 (hsym _ _ h)) (fun h => hnw12 (hsym _ _ h)) hnxw1
            rw [hav0 u hu, hav0 w2 hw2S, hav0 x hxS, hav0 y hyS, hav0 w1 hw1S] at hne
            simp at hne
        · refine twofree_bipartite S adj av Nu hNu_ind ?_
          intro a ha b hb hab hadj
          obtain ⟨haS, haN⟩ := mem_sdiff.mp ha; obtain ⟨hbS, hbN⟩ := mem_sdiff.mp hb
          rw [hS_all] at haS hbS; simp only [mem_insert, mem_singleton] at haS hbS
          rcases haS with rfl|rfl|rfl|rfl|rfl
          · rcases hbS with rfl|rfl|rfl|rfl|rfl
            · exact hab rfl
            · exact hbN hw1N
            · exact hbN hw2N
            · exact hnxu hadj
            · exact hnyu hadj
          · exact haN hw1N
          · exact haN hw2N
          · rcases hbS with rfl|rfl|rfl|rfl|rfl
            · exact hnxu (hsym _ _ hadj)
            · exact hbN hw1N
            · exact hbN hw2N
            · exact hab rfl
            · exact hxyA hadj
          · rcases hbS with rfl|rfl|rfl|rfl|rfl
            · exact hnyu (hsym _ _ hadj)
            · exact hbN hw1N
            · exact hbN hw2N
            · exact hxyA (hsym _ _ hadj)
            · exact hab rfl

end E19H44H2R1Leaf3
end


open Finset

namespace E19H44H2R1CaseA

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkT3 (L : Finset Block13) := L.filter fun b => b.card = 3
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private def inter13 (a b : Block13) : Prop := (a ∩ b).Nonempty

private lemma inter13_symm (a b : Block13) : inter13 a b → inter13 b a := by
  intro h; rwa [inter13, inter_comm]

private lemma pair_card2_other {a b : Fin 13} (hab : a ≠ b) {s : Block13}
    (hs : s.card = 3) (ha : a ∈ s) (hb : b ∈ s) :
    ∃ c : Fin 13, c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  have h1 : ((s.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hs]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  have hcE : c ∈ (s.erase a).erase b := hc.symm ▸ mem_singleton_self c
  have hcb : c ≠ b := (mem_erase.mp hcE).1
  have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hcE).2).1
  refine ⟨c, hca, hcb, ?_⟩
  rw [← insert_erase ha, ← insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), hc]

private lemma inter_eq_singleton_of_ne {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block13} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) (hi : (a ∩ b).Nonempty) :
    ∃ x : Fin 13, a ∩ b = {x} := by
  have h1 := hlin a ha b hb hne
  have hpos := Finset.card_pos.mpr hi
  exact Finset.card_eq_one.mp (by omega)

/- K3 structure: 3 pairwise distinct, pairwise intersecting 3-blocks form either a star or a triangle. -/
private lemma k3_structure {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {t1 t2 t3 : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hi12 : (t1 ∩ t2).Nonempty) (hi13 : (t1 ∩ t3).Nonempty) (hi23 : (t2 ∩ t3).Nonempty) :
    (∃ w : Fin 13, w ∈ t1 ∧ w ∈ t2 ∧ w ∈ t3 ∧
      (t1.erase w).card = 2 ∧ (t2.erase w).card = 2 ∧ (t3.erase w).card = 2 ∧
      Disjoint (t1.erase w) (t2.erase w) ∧ Disjoint (t1.erase w) (t3.erase w) ∧ Disjoint (t2.erase w) (t3.erase w)) ∨
    (∃ a b c x y z : Fin 13,
      a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z ∧
      b ≠ c ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧
      c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      t1 = {a, b, x} ∧ t2 = {a, c, y} ∧ t3 = {b, c, z}) := by
  obtain ⟨h1L, h1c⟩ := mem_filter.mp ht1
  obtain ⟨h2L, h2c⟩ := mem_filter.mp ht2
  obtain ⟨h3L, h3c⟩ := mem_filter.mp ht3
  obtain ⟨a, ha12⟩ := inter_eq_singleton_of_ne hlin h1L h2L h12 hi12
  obtain ⟨b, hb13⟩ := inter_eq_singleton_of_ne hlin h1L h3L h13 hi13
  obtain ⟨c, hc23⟩ := inter_eq_singleton_of_ne hlin h2L h3L h23 hi23
  have ha1 : a ∈ t1 := (mem_inter.mp (ha12.symm ▸ mem_singleton_self a)).1
  have ha2 : a ∈ t2 := (mem_inter.mp (ha12.symm ▸ mem_singleton_self a)).2
  have hb1 : b ∈ t1 := (mem_inter.mp (hb13.symm ▸ mem_singleton_self b)).1
  have hb3 : b ∈ t3 := (mem_inter.mp (hb13.symm ▸ mem_singleton_self b)).2
  have hc2 : c ∈ t2 := (mem_inter.mp (hc23.symm ▸ mem_singleton_self c)).1
  have hc3 : c ∈ t3 := (mem_inter.mp (hc23.symm ▸ mem_singleton_self c)).2
  by_cases hab : a = b
  · subst hab
    left
    refine ⟨a, ha1, ha2, hb3, by rw [card_erase_of_mem ha1, h1c], by rw [card_erase_of_mem ha2, h2c],
      by rw [card_erase_of_mem hb3, h3c], ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro u hu1 hu2
      have hu12 : u ∈ ({a} : Finset (Fin 13)) := ha12 ▸ mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩
      exact (mem_erase.mp hu1).1 (mem_singleton.mp hu12)
    · rw [Finset.disjoint_left]; intro u hu1 hu3
      have hu13 : u ∈ ({a} : Finset (Fin 13)) := hb13 ▸ mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu3).2⟩
      exact (mem_erase.mp hu1).1 (mem_singleton.mp hu13)
    · rw [Finset.disjoint_left]; intro u hu2 hu3
      have hca : a = c := mem_singleton.mp (hc23 ▸ mem_inter.mpr ⟨ha2, hb3⟩)
      have hu23 : u ∈ ({a} : Finset (Fin 13)) := (hca ▸ hc23) ▸ mem_inter.mpr ⟨(mem_erase.mp hu2).2, (mem_erase.mp hu3).2⟩
      exact (mem_erase.mp hu2).1 (mem_singleton.mp hu23)
  · right
    have hac : a ≠ c := fun h => hab (mem_singleton.mp (hb13 ▸ mem_inter.mpr ⟨ha1, h ▸ hc3⟩))
    have hbc : b ≠ c := fun h => (Ne.symm hab) (mem_singleton.mp (ha12 ▸ mem_inter.mpr ⟨hb1, h ▸ hc2⟩))
    obtain ⟨x, hxa, hxb, ht1eq⟩ := pair_card2_other hab h1c ha1 hb1
    obtain ⟨y, hya, hyc, ht2eq⟩ := pair_card2_other hac h2c ha2 hc2
    obtain ⟨z, hzb, hzc, ht3eq⟩ := pair_card2_other hbc h3c hb3 hc3
    have hxc : x ≠ c := fun h => hxa (mem_singleton.mp (ha12 ▸ mem_inter.mpr ⟨ht1eq.symm ▸ by simp, h ▸ hc2⟩))
    have hyb : y ≠ b := fun h => hya (mem_singleton.mp (ha12 ▸ mem_inter.mpr ⟨h ▸ hb1, ht2eq.symm ▸ by simp⟩))
    have hza : z ≠ a := fun h => hzb (mem_singleton.mp (hb13 ▸ mem_inter.mpr ⟨h ▸ ha1, ht3eq.symm ▸ by simp⟩))
    have hxy : x ≠ y := fun h => hxa (mem_singleton.mp (ha12 ▸ mem_inter.mpr ⟨ht1eq.symm ▸ by simp, h ▸ ht2eq.symm ▸ by simp⟩))
    have hxz : x ≠ z := fun h => hxb (mem_singleton.mp (hb13 ▸ mem_inter.mpr ⟨ht1eq.symm ▸ by simp, h ▸ ht3eq.symm ▸ by simp⟩))
    have hyz : y ≠ z := fun h => hyc (mem_singleton.mp (hc23 ▸ mem_inter.mpr ⟨ht2eq.symm ▸ by simp, h ▸ ht3eq.symm ▸ by simp⟩))
    exact ⟨a, b, c, x, y, z, hab, hac, hxa.symm, hya.symm, hza.symm, hbc, hxb.symm, hyb.symm, hzb.symm,
      hxc.symm, hyc.symm, hzc.symm, hxy, hxz, hyz, ht1eq, ht2eq, ht3eq⟩

/- Transversals of 3 pairwise disjoint pairs: card <= 4, and vertex of deg >= 2 blocks pairing with other pairs. -/
private lemma trans3_card_le4 {P1 P2 P3 : Block13}
    (h1 : P1.card = 2) (h2 : P2.card = 2) (_h3 : P3.card = 2)
    (hd12 : Disjoint P1 P2)
    (F : Finset Block13)
    (hlinF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hhit1 : ∀ b ∈ F, (b ∩ P1).Nonempty)
    (hhit2 : ∀ b ∈ F, (b ∩ P2).Nonempty) :
    F.card ≤ 4 := by
  classical
  let f : Block13 → Fin 13 × Fin 13 := fun b =>
    (if h : (b ∩ P1).Nonempty then h.choose else 0,
     if h : (b ∩ P2).Nonempty then h.choose else 0)
  have hf_mem : ∀ b ∈ F, f b ∈ P1 ×ˢ P2 := fun b hb => by
    simp only [f, mem_product, dif_pos (hhit1 b hb), dif_pos (hhit2 b hb)]
    exact ⟨(mem_inter.mp (hhit1 b hb).choose_spec).2, (mem_inter.mp (hhit2 b hb).choose_spec).2⟩
  have hf_inj : Set.InjOn f ↑F := by
    intro a ha b hb heq
    by_contra hne
    have h1a := (hhit1 a ha).choose_spec; have h2a := (hhit2 a ha).choose_spec
    have h1b := (hhit1 b hb).choose_spec; have h2b := (hhit2 b hb).choose_spec
    have he1 : (hhit1 a ha).choose = (hhit1 b hb).choose := by
      have := congrArg Prod.fst heq; simp only [f, dif_pos (hhit1 a ha), dif_pos (hhit1 b hb)] at this; exact this
    have he2 : (hhit2 a ha).choose = (hhit2 b hb).choose := by
      have := congrArg Prod.snd heq; simp only [f, dif_pos (hhit2 a ha), dif_pos (hhit2 b hb)] at this; exact this
    have hne12 : (hhit1 a ha).choose ≠ (hhit2 a ha).choose := fun h =>
      Finset.disjoint_left.mp hd12 (mem_inter.mp h1a).2 (h ▸ (mem_inter.mp h2a).2)
    have hsub : ({(hhit1 a ha).choose, (hhit2 a ha).choose} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp h1a).1, he1 ▸ (mem_inter.mp h1b).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h2a).1, he2 ▸ (mem_inter.mp h2b).1⟩))
    have hc2 := card_le_card hsub; rw [card_pair hne12] at hc2
    have hle1 := hlinF a ha b hb hne; omega
  have hle := card_le_card (Finset.image_subset_iff.mpr hf_mem)
  rw [card_image_of_injOn hf_inj, card_product, h1, h2] at hle; exact hle

/- If u ∈ P1 is in >= 2 blocks of F (each hitting P2 in >= 1, pairwise <= 1-inter, and <= 1 in P1/P2),
   then u is paired in F with EVERY vertex of P2, so NO block A (<=1-inter with F) can contain u and any v ∈ P2! -/
private lemma trans3_deg2_blocks_pair {P1 P2 : Block13}
    (h2 : P2.card = 2) (hd12 : Disjoint P1 P2)
    {b1 b2 : Block13} (_hne : b1 ≠ b2) (hlin12 : (b1 ∩ b2).card ≤ 1)
    {u : Fin 13} (hu1 : u ∈ P1) (hub1 : u ∈ b1) (hub2 : u ∈ b2)
    (h1p2 : (b1 ∩ P2).Nonempty) (h2p2 : (b2 ∩ P2).Nonempty)
    {A : Block13} (hA1 : (A ∩ b1).card ≤ 1) (hA2 : (A ∩ b2).card ≤ 1)
    (huA : u ∈ A) :
    Disjoint A P2 := by
  obtain ⟨v1, hv1⟩ := h1p2; obtain ⟨v2, hv2⟩ := h2p2
  obtain ⟨hv1b, hv1p⟩ := mem_inter.mp hv1; obtain ⟨hv2b, hv2p⟩ := mem_inter.mp hv2
  have hu_ne1 : u ≠ v1 := fun h => Finset.disjoint_left.mp hd12 hu1 (h ▸ hv1p)
  have hu_ne2 : u ≠ v2 := fun h => Finset.disjoint_left.mp hd12 hu1 (h ▸ hv2p)
  have hv12 : v1 ≠ v2 := fun h => by
    have hsub : ({u, v1} : Block13) ⊆ b1 ∩ b2 :=
      insert_subset (mem_inter.mpr ⟨hub1, hub2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1b, h ▸ hv2b⟩))
    have := card_le_card hsub; rw [card_pair hu_ne1] at this; omega
  have hP2eq : P2 = {v1, v2} := (eq_of_subset_of_card_le
    (insert_subset hv1p (singleton_subset_iff.mpr hv2p)) (by rw [card_pair hv12, h2])).symm
  rw [Finset.disjoint_left]; intro v hvA hvP
  rw [hP2eq] at hvP; simp only [mem_insert, mem_singleton] at hvP
  rcases hvP with rfl | rfl
  · have hsub : ({u, v} : Block13) ⊆ A ∩ b1 :=
      insert_subset (mem_inter.mpr ⟨huA, hub1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvA, hv1b⟩))
    have := card_le_card hsub; rw [card_pair hu_ne1] at this; omega
  · have hsub : ({u, v} : Block13) ⊆ A ∩ b2 :=
      insert_subset (mem_inter.mpr ⟨huA, hub2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvA, hv2b⟩))
    have := card_le_card hsub; rw [card_pair hu_ne2] at this; omega

/- Transversals of 4 pairwise disjoint pairs: card <= 2! -/
private lemma trans4_card_le2 {P1 P2 P3 P4 : Block13}
    (h1 : P1.card = 2) (h2 : P2.card = 2) (h3 : P3.card = 2) (h4 : P4.card = 2)
    (hd12 : Disjoint P1 P2) (hd13 : Disjoint P1 P3) (hd14 : Disjoint P1 P4)
    (hd23 : Disjoint P2 P3) (hd24 : Disjoint P2 P4) (hd34 : Disjoint P3 P4)
    (F : Finset Block13)
    (hlinF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hh1 : ∀ b ∈ F, (b ∩ P1).Nonempty) (hh2 : ∀ b ∈ F, (b ∩ P2).Nonempty)
    (hh3 : ∀ b ∈ F, (b ∩ P3).Nonempty) (hh4 : ∀ b ∈ F, (b ∩ P4).Nonempty) :
    F.card ≤ 2 := by
  by_contra hgt
  have h3le : 3 ≤ F.card := by omega
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨b2, hb2E⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hb1]; omega : 0 < (F.erase b1).card)
  obtain ⟨h21, hb2⟩ := mem_erase.mp hb2E
  obtain ⟨b3, hb3E⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hb2E, card_erase_of_mem hb1]; omega : 0 < ((F.erase b1).erase b2).card)
  obtain ⟨h32, hb3E1⟩ := mem_erase.mp hb3E; obtain ⟨h31, hb3⟩ := mem_erase.mp hb3E1
  -- Two of b1, b2, b3 must share a vertex in P1 (since P1.card = 2)!
  obtain ⟨x1, hx1⟩ := hh1 b1 hb1; obtain ⟨x2, hx2⟩ := hh1 b2 hb2; obtain ⟨x3, hx3⟩ := hh1 b3 hb3
  obtain ⟨hx1b, hx1p⟩ := mem_inter.mp hx1; obtain ⟨hx2b, hx2p⟩ := mem_inter.mp hx2; obtain ⟨hx3b, hx3p⟩ := mem_inter.mp hx3
  have hsh : x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
    by_contra hno; push Not at hno
    have hsub : ({x1, x2, x3} : Block13) ⊆ P1 := insert_subset hx1p (insert_subset hx2p (singleton_subset_iff.mpr hx3p))
    have hc3 : ({x1, x2, x3} : Block13).card = 3 := by rw [card_insert_of_notMem (by simp [hno.1, hno.2.1]), card_pair hno.2.2]
    have := card_le_card hsub; omega
  have hkill : ∀ a b c : Block13, a ∈ F → b ∈ F → c ∈ F → a ≠ b → a ≠ c → b ≠ c →
      ∀ u ∈ P1, u ∈ a → u ∈ b → False := by
    intro a b c ha hb hc hab hac hbc u huP hua hub
    -- On each of P2, P3, P4, a and b are disjoint (since u ∈ a ∩ b) and cover all 2 vertices!
    -- So c's vertex in P2, P3, P4 must lie in a or b -> by pigeonhole on 3 pairs, c hits a or b in >= 2!
    have hcover : ∀ (Pk : Block13), Pk.card = 2 → Disjoint P1 Pk →
        (a ∩ Pk).Nonempty → (b ∩ Pk).Nonempty → (c ∩ Pk).Nonempty →
        ∃ v ∈ c ∩ Pk, v ∈ a ∨ v ∈ b := by
      intro Pk hPk hd1k haP hbP hcP
      obtain ⟨va, hva⟩ := haP; obtain ⟨vb, hvb⟩ := hbP; obtain ⟨vc, hvc⟩ := hcP
      obtain ⟨hvab, hvap⟩ := mem_inter.mp hva; obtain ⟨hvbb, hvbp⟩ := mem_inter.mp hvb; obtain ⟨hvcb, hvcp⟩ := mem_inter.mp hvc
      have huv : u ≠ va := fun h => Finset.disjoint_left.mp hd1k huP (h ▸ hvap)
      have hvab_ne : va ≠ vb := fun h => by
        have hsub : ({u, va} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨hua, hub⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvab, h ▸ hvbb⟩))
        have := card_le_card hsub; rw [card_pair huv] at this; have := hlinF a ha b hb hab; omega
      have hPeq : Pk = {va, vb} := (eq_of_subset_of_card_le
        (insert_subset hvap (singleton_subset_iff.mpr hvbp)) (by rw [card_pair hvab_ne, hPk])).symm
      rw [hPeq] at hvcp; simp only [mem_insert, mem_singleton] at hvcp
      rcases hvcp with rfl | rfl
      · exact ⟨vc, hvc, Or.inl hvab⟩
      · exact ⟨vc, hvc, Or.inr hvbb⟩
    obtain ⟨v2, hv2, hv2ab⟩ := hcover P2 h2 hd12 (hh2 a ha) (hh2 b hb) (hh2 c hc)
    obtain ⟨v3, hv3, hv3ab⟩ := hcover P3 h3 hd13 (hh3 a ha) (hh3 b hb) (hh3 c hc)
    obtain ⟨v4, hv4, hv4ab⟩ := hcover P4 h4 hd14 (hh4 a ha) (hh4 b hb) (hh4 c hc)
    have h23 : v2 ≠ v3 := fun h => Finset.disjoint_left.mp hd23 (mem_inter.mp hv2).2 (h ▸ (mem_inter.mp hv3).2)
    have h24 : v2 ≠ v4 := fun h => Finset.disjoint_left.mp hd24 (mem_inter.mp hv2).2 (h ▸ (mem_inter.mp hv4).2)
    have h34 : v3 ≠ v4 := fun h => Finset.disjoint_left.mp hd34 (mem_inter.mp hv3).2 (h ▸ (mem_inter.mp hv4).2)
    have hbad : ∀ x y : Fin 13, x ≠ y → ∀ d ∈ F, c ≠ d → x ∈ c → x ∈ d → y ∈ c → y ∈ d → False := by
      intro x y hxy d hd hcd hxc hxd hyc hyd
      have hsub : ({x, y} : Block13) ⊆ c ∩ d :=
        insert_subset (mem_inter.mpr ⟨hxc, hxd⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyc, hyd⟩))
      have := card_le_card hsub; rw [card_pair hxy] at this; have := hlinF c hc d hd hcd; omega
    rcases hv2ab with h2a | h2b <;> rcases hv3ab with h3a | h3b <;> rcases hv4ab with h4a | h4b
    · exact hbad v2 v3 h23 a ha hac.symm (mem_inter.mp hv2).1 h2a (mem_inter.mp hv3).1 h3a
    · exact hbad v2 v3 h23 a ha hac.symm (mem_inter.mp hv2).1 h2a (mem_inter.mp hv3).1 h3a
    · exact hbad v2 v4 h24 a ha hac.symm (mem_inter.mp hv2).1 h2a (mem_inter.mp hv4).1 h4a
    · exact hbad v3 v4 h34 b hb hbc.symm (mem_inter.mp hv3).1 h3b (mem_inter.mp hv4).1 h4b
    · exact hbad v3 v4 h34 a ha hac.symm (mem_inter.mp hv3).1 h3a (mem_inter.mp hv4).1 h4a
    · exact hbad v2 v4 h24 b hb hbc.symm (mem_inter.mp hv2).1 h2b (mem_inter.mp hv4).1 h4b
    · exact hbad v2 v3 h23 b hb hbc.symm (mem_inter.mp hv2).1 h2b (mem_inter.mp hv3).1 h3b
    · exact hbad v2 v3 h23 b hb hbc.symm (mem_inter.mp hv2).1 h2b (mem_inter.mp hv3).1 h3b
  rcases hsh with h | h | h
  · exact hkill b1 b2 b3 hb1 hb2 hb3 h21.symm h31.symm h32.symm x1 hx1p hx1b (h ▸ hx2b)
  · exact hkill b1 b3 b2 hb1 hb3 hb2 h31.symm h21.symm h32 x1 hx1p hx1b (h ▸ hx3b)
  · exact hkill b2 b3 b1 hb2 hb3 hb1 h32.symm h21 h31 x2 hx2p hx2b (h ▸ hx3b)

/- Degree-4 bound at center of k disjoint-rest triples: 3 * mkD4 L w <= 12 - 2k -/
private lemma deg4_at_star3 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {w : Fin 13} {t1 t2 t3 : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hw1 : w ∈ t1) (hw2 : w ∈ t2) (hw3 : w ∈ t3) :
    mkD4 L w ≤ 2 := by
  let Bw := L.filter fun b => b.card = 4 ∧ w ∈ b
  have hdisj : ∀ b ∈ Bw, ∀ t ∈ ({t1, t2, t3} : Finset Block13), Disjoint (b.erase w) (t.erase w) := by
    intro b hb t ht
    obtain ⟨hbL, hb4, hbw⟩ := mem_filter.mp hb
    have htw : t ∈ mkT3 L ∧ w ∈ t := by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by assumption, by assumption⟩
    have hne : b ≠ t := fun h => by subst h; have := (mem_filter.mp htw.1).2; omega
    rw [Finset.disjoint_left]; intro u hub hut
    have hsub : ({w, u} : Block13) ⊆ b ∩ t :=
      insert_subset (mem_inter.mpr ⟨hbw, htw.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hub).2, (mem_erase.mp hut).2⟩))
    have := card_le_card hsub; rw [card_pair (mem_erase.mp hub).1.symm] at this
    have := hlin b hbL t (mem_filter.mp htw.1).1 hne; omega
  have hS6_c : (t1.erase w ∪ t2.erase w ∪ t3.erase w).card = 6 := by
    have hd12 : Disjoint (t1.erase w) (t2.erase w) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have hsub : ({w, u} : Block13) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨hw1, hw2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := card_le_card hsub; rw [card_pair (mem_erase.mp h1).1.symm] at this
      have := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12; omega
    have hd13 : Disjoint (t1.erase w) (t3.erase w) := by
      rw [Finset.disjoint_left]; intro u h1 h3
      have hsub : ({w, u} : Block13) ⊆ t1 ∩ t3 :=
        insert_subset (mem_inter.mpr ⟨hw1, hw3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h3).2⟩))
      have := card_le_card hsub; rw [card_pair (mem_erase.mp h1).1.symm] at this
      have := hlin t1 (mem_filter.mp ht1).1 t3 (mem_filter.mp ht3).1 h13; omega
    have hd23 : Disjoint (t2.erase w) (t3.erase w) := by
      rw [Finset.disjoint_left]; intro u h2 h3
      have hsub : ({w, u} : Block13) ⊆ t2 ∩ t3 :=
        insert_subset (mem_inter.mpr ⟨hw2, hw3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h2).2, (mem_erase.mp h3).2⟩))
      have := card_le_card hsub; rw [card_pair (mem_erase.mp h2).1.symm] at this
      have := hlin t2 (mem_filter.mp ht2).1 t3 (mem_filter.mp ht3).1 h23; omega
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        card_union_of_disjoint hd12, card_erase_of_mem hw1, card_erase_of_mem hw2, card_erase_of_mem hw3,
        (mem_filter.mp ht1).2, (mem_filter.mp ht2).2, (mem_filter.mp ht3).2]
  have hU_c : (Bw.biUnion (fun b => b.erase w)).card = 3 * Bw.card := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun b hb => by
        obtain ⟨_, hb4, hbw⟩ := mem_filter.mp hb; rw [card_erase_of_mem hbw, hb4]]
      rw [sum_const, smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      change Disjoint (a.erase w) (b.erase w)
      rw [Finset.disjoint_left]; intro u hua hub
      have hsub : ({w, u} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩))
      have := card_le_card hsub; rw [card_pair (mem_erase.mp hua).1.symm] at this
      have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab; omega
  have hdisjU : Disjoint (Bw.biUnion (fun b => b.erase w)) (insert w (t1.erase w ∪ t2.erase w ∪ t3.erase w)) := by
    rw [Finset.disjoint_left]; intro u huU huS
    obtain ⟨b, hb, hub⟩ := mem_biUnion.mp huU
    simp only [mem_insert, mem_union] at huS
    rcases huS with rfl | (h | h) | h
    · exact (mem_erase.mp hub).1 rfl
    · exact Finset.disjoint_left.mp (hdisj b hb t1 (by simp)) hub h
    · exact Finset.disjoint_left.mp (hdisj b hb t2 (by simp)) hub h
    · exact Finset.disjoint_left.mp (hdisj b hb t3 (by simp)) hub h
  have hS7_c : (insert w (t1.erase w ∪ t2.erase w ∪ t3.erase w)).card = 7 := by
    rw [card_insert_of_notMem (by simp [mem_erase]), hS6_c]
  have hle13 : (Bw.biUnion (fun b => b.erase w) ∪ insert w (t1.erase w ∪ t2.erase w ∪ t3.erase w)).card ≤ 13 := by
    have := card_le_univ (Bw.biUnion (fun b => b.erase w) ∪ insert w (t1.erase w ∪ t2.erase w ∪ t3.erase w))
    rwa [Fintype.card_fin] at this
  rw [card_union_of_disjoint hdisjU, hU_c, hS7_c] at hle13
  change Bw.card ≤ 2; omega

/- Similarly for 4 triples at w: mkD4 L w <= 1 -/
private lemma deg4_at_star4 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {w : Fin 13} {t1 t2 t3 t4 : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L) (ht4 : t4 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    (hw1 : w ∈ t1) (hw2 : w ∈ t2) (hw3 : w ∈ t3) (hw4 : w ∈ t4) :
    mkD4 L w ≤ 1 := by
  let Bw := L.filter fun b => b.card = 4 ∧ w ∈ b
  let Ts : Finset Block13 := {t1, t2, t3, t4}
  have hpair_disj : ∀ a ∈ Bw ∪ Ts, ∀ b ∈ Bw ∪ Ts, a ≠ b → Disjoint (a.erase w) (b.erase w) := by
    intro a ha b hb hab
    have haL : a ∈ L ∧ w ∈ a := by
      rcases mem_union.mp ha with h | h
      · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
      · simp only [Ts, mem_insert, mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl <;> exact ⟨(mem_filter.mp (by assumption)).1, by assumption⟩
    have hbL : b ∈ L ∧ w ∈ b := by
      rcases mem_union.mp hb with h | h
      · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
      · simp only [Ts, mem_insert, mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl <;> exact ⟨(mem_filter.mp (by assumption)).1, by assumption⟩
    rw [Finset.disjoint_left]; intro u hua hub
    have hsub : ({w, u} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨haL.2, hbL.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩))
    have := card_le_card hsub; rw [card_pair (mem_erase.mp hua).1.symm] at this
    have := hlin a haL.1 b hbL.1 hab; omega
  have hdisjBT : Disjoint Bw Ts := by
    rw [Finset.disjoint_left]; intro b hb hT
    have hb4 := (mem_filter.mp hb).2.1
    simp only [Ts, mem_insert, mem_singleton] at hT
    rcases hT with rfl|rfl|rfl|rfl
    · have := (mem_filter.mp ht1).2; omega
    · have := (mem_filter.mp ht2).2; omega
    · have := (mem_filter.mp ht3).2; omega
    · have := (mem_filter.mp ht4).2; omega
  have hU_c : ((Bw ∪ Ts).biUnion (fun b => b.erase w)).card = 3 * Bw.card + 8 := by
    rw [card_biUnion (fun a ha b hb hab => hpair_disj a ha b hb hab), sum_union hdisjBT]
    have h1 : ∑ b ∈ Bw, (b.erase w).card = 3 * Bw.card := by
      rw [sum_congr rfl fun b hb => by rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1],
          sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ Ts, (t.erase w).card = 8 := by
      have hTs4 : Ts.card = 4 := by
        simp only [Ts]
        rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
      have hconst2 : ∀ t ∈ Ts, (t.erase w).card = 2 := fun t ht => by
        simp only [Ts, mem_insert, mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl
        · rw [card_erase_of_mem hw1, (mem_filter.mp ht1).2]
        · rw [card_erase_of_mem hw2, (mem_filter.mp ht2).2]
        · rw [card_erase_of_mem hw3, (mem_filter.mp ht3).2]
        · rw [card_erase_of_mem hw4, (mem_filter.mp ht4).2]
      rw [sum_congr rfl hconst2, sum_const, smul_eq_mul, hTs4]
    rw [h1, h2]
  have hwn : w ∉ (Bw ∪ Ts).biUnion (fun b => b.erase w) := by
    intro h; obtain ⟨b, _, hb⟩ := mem_biUnion.mp h; exact (mem_erase.mp hb).1 rfl
  have hle13 : (insert w ((Bw ∪ Ts).biUnion (fun b => b.erase w))).card ≤ 13 := by
    have := card_le_univ (insert w ((Bw ∪ Ts).biUnion (fun b => b.erase w))); rwa [Fintype.card_fin] at this
  rw [card_insert_of_notMem hwn, hU_c] at hle13
  change Bw.card ≤ 1; omega

/- And for 5 triples at w: mkD4 L w = 0 -/
private lemma deg4_at_star5 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {w : Fin 13} {t1 t2 t3 t4 t5 : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L) (ht4 : t4 ∈ mkT3 L) (ht5 : t5 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h15 : t1 ≠ t5)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h25 : t2 ≠ t5) (h34 : t3 ≠ t4) (h35 : t3 ≠ t5) (h45 : t4 ≠ t5)
    (hw1 : w ∈ t1) (hw2 : w ∈ t2) (hw3 : w ∈ t3) (hw4 : w ∈ t4) (hw5 : w ∈ t5) :
    mkD4 L w = 0 := by
  let Bw := L.filter fun b => b.card = 4 ∧ w ∈ b
  let Ts : Finset Block13 := {t1, t2, t3, t4, t5}
  have hpair_disj : ∀ a ∈ Bw ∪ Ts, ∀ b ∈ Bw ∪ Ts, a ≠ b → Disjoint (a.erase w) (b.erase w) := by
    intro a ha b hb hab
    have haL : a ∈ L ∧ w ∈ a := by
      rcases mem_union.mp ha with h | h
      · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
      · simp only [Ts, mem_insert, mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨(mem_filter.mp (by assumption)).1, by assumption⟩
    have hbL : b ∈ L ∧ w ∈ b := by
      rcases mem_union.mp hb with h | h
      · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
      · simp only [Ts, mem_insert, mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨(mem_filter.mp (by assumption)).1, by assumption⟩
    rw [Finset.disjoint_left]; intro u hua hub
    have hsub : ({w, u} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨haL.2, hbL.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩))
    have := card_le_card hsub; rw [card_pair (mem_erase.mp hua).1.symm] at this
    have := hlin a haL.1 b hbL.1 hab; omega
  have hdisjBT : Disjoint Bw Ts := by
    rw [Finset.disjoint_left]; intro b hb hT
    have hb4 := (mem_filter.mp hb).2.1
    simp only [Ts, mem_insert, mem_singleton] at hT
    rcases hT with rfl|rfl|rfl|rfl|rfl
    · have := (mem_filter.mp ht1).2; omega
    · have := (mem_filter.mp ht2).2; omega
    · have := (mem_filter.mp ht3).2; omega
    · have := (mem_filter.mp ht4).2; omega
    · have := (mem_filter.mp ht5).2; omega
  have hU_c : ((Bw ∪ Ts).biUnion (fun b => b.erase w)).card = 3 * Bw.card + 10 := by
    rw [card_biUnion (fun a ha b hb hab => hpair_disj a ha b hb hab), sum_union hdisjBT]
    have h1 : ∑ b ∈ Bw, (b.erase w).card = 3 * Bw.card := by
      rw [sum_congr rfl fun b hb => by rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1],
          sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ Ts, (t.erase w).card = 10 := by
      have hTs5 : Ts.card = 5 := by
        simp only [Ts]
        rw [card_insert_of_notMem (by simp [h12, h13, h14, h15]),
            card_insert_of_notMem (by simp [h23, h24, h25]),
            card_insert_of_notMem (by simp [h34, h35]), card_pair h45]
      have hconst2 : ∀ t ∈ Ts, (t.erase w).card = 2 := fun t ht => by
        simp only [Ts, mem_insert, mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl
        · rw [card_erase_of_mem hw1, (mem_filter.mp ht1).2]
        · rw [card_erase_of_mem hw2, (mem_filter.mp ht2).2]
        · rw [card_erase_of_mem hw3, (mem_filter.mp ht3).2]
        · rw [card_erase_of_mem hw4, (mem_filter.mp ht4).2]
        · rw [card_erase_of_mem hw5, (mem_filter.mp ht5).2]
      rw [sum_congr rfl hconst2, sum_const, smul_eq_mul, hTs5]
    rw [h1, h2]
  have hwn : w ∉ (Bw ∪ Ts).biUnion (fun b => b.erase w) := by
    intro h; obtain ⟨b, _, hb⟩ := mem_biUnion.mp h; exact (mem_erase.mp hb).1 rfl
  have hle13 : (insert w ((Bw ∪ Ts).biUnion (fun b => b.erase w))).card ≤ 13 := by
    have := card_le_univ (insert w ((Bw ∪ Ts).biUnion (fun b => b.erase w))); rwa [Fintype.card_fin] at this
  rw [card_insert_of_notMem hwn, hU_c] at hle13
  change Bw.card = 0; omega

/- Now prove ¬HasTightK3, ¬HasK4_U1, ¬HasO2, ¬HasO1, and C5 direct 8-coloring! -/

private lemma caseA_noTightK3 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A1 A2 : Block13} (hA1 : A1 ∈ mkL4 L) (hA2 : A2 ∈ mkL4 L) (hdisjA : Disjoint A1 A2)
    {Bs : Finset Block13} (hBs_sub : Bs ⊆ mkL4 L) (hBs_card : Bs.card = 5)
    (hA1n : A1 ∉ Bs) (hA2n : A2 ∉ Bs)
    {t1 t2 t3 : Block13} (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hi12 : (t1 ∩ t2).Nonempty) (hi13 : (t1 ∩ t3).Nonempty) (hi23 : (t2 ∩ t3).Nonempty)
    (hBs_hit : ∀ b ∈ Bs, (b ∩ t1).Nonempty ∧ (b ∩ t2).Nonempty ∧ (b ∩ t3).Nonempty)
    (hA_hit : ((A1 ∩ t1).Nonempty ∨ (A2 ∩ t1).Nonempty) ∧
              ((A1 ∩ t2).Nonempty ∨ (A2 ∩ t2).Nonempty) ∧
              ((A1 ∩ t3).Nonempty ∨ (A2 ∩ t3).Nonempty)) : False := by
  have hlin4 : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have h4_ne_3 : ∀ b ∈ mkL4 L, ∀ t ∈ mkT3 L, b ≠ t := fun b hb t ht h => by
    subst h; have h4 := (mem_filter.mp hb).2; have h3 := (mem_filter.mp ht).2; omega
  rcases k3_structure hlin ht1 ht2 ht3 h12 h13 h23 hi12 hi13 hi23 with
    ⟨w, hw1, hw2, hw3, hc1, hc2, hc3, hd12, hd13, hd23⟩ |
    ⟨a, b, c, x, y, z, hab, hac, hax, hay, haz, hbc, hbx, hby, hbz, hcx, hcy, hcz, hxy, hxz, hyz, ht1e, ht2e, ht3e⟩
  · -- Star at w!
    let P1 := t1.erase w; let P2 := t2.erase w; let P3 := t3.erase w
    let S6 := P1 ∪ P2 ∪ P3
    have hS6c : S6.card = 6 := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, hc1, hc2, hc3]
    have hwnS6 : w ∉ S6 := by simp [S6, P1, P2, P3, mem_erase]
    have hBw_le2 : mkD4 L w ≤ 2 := deg4_at_star3 hlin ht1 ht2 ht3 h12 h13 h23 hw1 hw2 hw3
    let F := Bs.filter fun d => w ∉ d
    let BwB := Bs.filter fun d => w ∈ d
    have hFB_sum : F.card + BwB.card = 5 := by
      have hsp := card_filter_add_card_filter_not (s := Bs) (p := fun d : Block13 => w ∈ d)
      rw [hBs_card] at hsp; change BwB.card + F.card = 5 at hsp; omega
    have hF_hit : ∀ d ∈ F, (d ∩ P1).Nonempty ∧ (d ∩ P2).Nonempty ∧ (d ∩ P3).Nonempty := fun d hd => by
      obtain ⟨hdB, hwn⟩ := mem_filter.mp hd
      obtain ⟨h1, h2, h3⟩ := hBs_hit d hdB
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := h1; obtain ⟨hud, hu1⟩ := mem_inter.mp hu
        exact ⟨u, mem_inter.mpr ⟨hud, mem_erase.mpr ⟨fun h => hwn (h ▸ hud), hu1⟩⟩⟩
      · obtain ⟨u, hu⟩ := h2; obtain ⟨hud, hu2⟩ := mem_inter.mp hu
        exact ⟨u, mem_inter.mpr ⟨hud, mem_erase.mpr ⟨fun h => hwn (h ▸ hud), hu2⟩⟩⟩
      · obtain ⟨u, hu⟩ := h3; obtain ⟨hud, hu3⟩ := mem_inter.mp hu
        exact ⟨u, mem_inter.mpr ⟨hud, mem_erase.mpr ⟨fun h => hwn (h ▸ hud), hu3⟩⟩⟩
    have hF_le4 : F.card ≤ 4 := trans3_card_le4 hc1 hc2 hc3 hd12 F
      (fun u hu v hv => hlin4 u (hBs_sub (mem_filter.mp hu).1) v (hBs_sub (mem_filter.mp hv).1))
      (fun d hd => (hF_hit d hd).1) (fun d hd => (hF_hit d hd).2.1)
    have hBwB_le : BwB.card ≤ mkD4 L w := by
      apply card_le_card; intro d hd
      obtain ⟨hdB, hwd⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp (hBs_sub hdB)).1, (mem_filter.mp (hBs_sub hdB)).2, hwd⟩
    -- Helper: any 4-block A disjoint from F (A ∉ F) has at most 1 vertex in each P_k
    have hA_le1_Pk : ∀ A ∈ mkL4 L, (A ∩ P1).card ≤ 1 ∧ (A ∩ P2).card ≤ 1 ∧ (A ∩ P3).card ≤ 1 := fun A hA => by
      refine ⟨le_trans (card_le_card (inter_subset_inter_left (erase_subset w t1))) (hlin A (mem_filter.mp hA).1 t1 (mem_filter.mp ht1).1 (h4_ne_3 A hA t1 ht1)),
        le_trans (card_le_card (inter_subset_inter_left (erase_subset w t2))) (hlin A (mem_filter.mp hA).1 t2 (mem_filter.mp ht2).1 (h4_ne_3 A hA t2 ht2)),
        le_trans (card_le_card (inter_subset_inter_left (erase_subset w t3))) (hlin A (mem_filter.mp hA).1 t3 (mem_filter.mp ht3).1 (h4_ne_3 A hA t3 ht3))⟩
    -- Helper: if 2 blocks of mkL4 L contain w, their union covers all of Fin 13 \ S6!
    -- So any 4-block A missing w has |A ∩ S6| >= 2 (and if Disjoint A one_of_them, |A ∩ S6| >= 3)!
    have h2w_cover : ∀ d1 d2 : Block13, d1 ∈ mkL4 L → d2 ∈ mkL4 L → d1 ≠ d2 → w ∈ d1 → w ∈ d2 →
        (∀ A ∈ mkL4 L, A ≠ d1 → A ≠ d2 → w ∉ A → 2 ≤ (A ∩ S6).card) ∧
        (∀ A ∈ mkL4 L, Disjoint A d1 → A ≠ d2 → 3 ≤ (A ∩ S6).card) := by
      intro d1 d2 hd1 hd2 h12w hw_d1 hw_d2
      have hdisj_d : Disjoint (d1.erase w) (d2.erase w) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have hsub : ({w, u} : Block13) ⊆ d1 ∩ d2 :=
          insert_subset (mem_inter.mpr ⟨hw_d1, hw_d2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
        have := card_le_card hsub; rw [card_pair (mem_erase.mp h1).1.symm] at this; have := hlin4 d1 hd1 d2 hd2 h12w; omega
      have hdisj_S6 : ∀ d ∈ ({d1, d2} : Finset Block13), Disjoint (d.erase w) S6 := by
        intro d hd; simp only [mem_insert, mem_singleton] at hd
        have hd' : d ∈ mkL4 L ∧ w ∈ d := by rcases hd with rfl|rfl <;> exact ⟨by assumption, by assumption⟩
        rw [Finset.disjoint_left]; intro u hu huS
        have hnot : ∀ t ∈ mkT3 L, w ∈ t → u ∉ t.erase w := fun t ht hwt hut => by
          have hsub : ({w, u} : Block13) ⊆ d ∩ t :=
            insert_subset (mem_inter.mpr ⟨hd'.2, hwt⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, (mem_erase.mp hut).2⟩))
          have := card_le_card hsub; rw [card_pair (mem_erase.mp hu).1.symm] at this
          have := hlin d (mem_filter.mp hd'.1).1 t (mem_filter.mp ht).1 (h4_ne_3 d hd'.1 t ht); omega
        simp only [S6, mem_union] at huS
        rcases huS with (h|h)|h
        · exact hnot t1 ht1 hw1 h
        · exact hnot t2 ht2 hw2 h
        · exact hnot t3 ht3 hw3 h
      have hU_eq : S6 ∪ d1 ∪ d2 = Finset.univ := by
        have hdisj1 : Disjoint (insert w S6) (d1.erase w) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases mem_insert.mp h1 with rfl | h1'
          · exact (mem_erase.mp h2).1 rfl
          · exact Finset.disjoint_left.mp (hdisj_S6 d1 (by simp)) h2 h1'
        have hdisj2 : Disjoint (insert w S6 ∪ d1.erase w) (d2.erase w) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases mem_union.mp h1 with h1' | h1'
          · rcases mem_insert.mp h1' with rfl | h1''
            · exact (mem_erase.mp h2).1 rfl
            · exact Finset.disjoint_left.mp (hdisj_S6 d2 (by simp)) h2 h1''
          · exact Finset.disjoint_left.mp hdisj_d h1' h2
        have h13 : (insert w S6 ∪ d1.erase w ∪ d2.erase w).card = 13 := by
          rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_insert_of_notMem hwnS6,
              hS6c, card_erase_of_mem hw_d1, card_erase_of_mem hw_d2, (mem_filter.mp hd1).2, (mem_filter.mp hd2).2]
        have huniv : insert w S6 ∪ d1.erase w ∪ d2.erase w = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h13)
        ext u; simp only [mem_univ, iff_true]
        have hu := huniv ▸ mem_univ u
        simp only [mem_union, mem_insert, mem_erase] at hu ⊢
        rcases hu with ((rfl | h) | ⟨_, h⟩) | ⟨_, h⟩
        · exact Or.inl (Or.inr hw_d1)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      constructor
      · intro A hA hAd1 hAd2 hwnA
        have hsub : A ⊆ (A ∩ S6) ∪ (A ∩ d1) ∪ (A ∩ d2) := fun u hu => by
          have : u ∈ S6 ∪ d1 ∪ d2 := hU_eq ▸ mem_univ u
          simp only [mem_union, mem_inter] at this ⊢
          rcases this with (h|h)|h
          · exact Or.inl (Or.inl ⟨hu, h⟩)
          · exact Or.inl (Or.inr ⟨hu, h⟩)
          · exact Or.inr ⟨hu, h⟩
        have hle := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
        have hA4 := (mem_filter.mp hA).2
        have hi1 := hlin4 A hA d1 hd1 hAd1; have hi2 := hlin4 A hA d2 hd2 hAd2; omega
      · intro A hA hdisj1 hAd2
        have hsub : A ⊆ (A ∩ S6) ∪ (A ∩ d2) := fun u hu => by
          have : u ∈ S6 ∪ d1 ∪ d2 := hU_eq ▸ mem_univ u
          simp only [mem_union, mem_inter] at this ⊢
          rcases this with (h|h)|h
          · exact Or.inl ⟨hu, h⟩
          · exact absurd h (Finset.disjoint_left.mp hdisj1 hu)
          · exact Or.inr ⟨hu, h⟩
        have hle := le_trans (card_le_card hsub) (card_union_le _ _)
        have hA4 := (mem_filter.mp hA).2; have hi2 := hlin4 A hA d2 hd2 hAd2; omega
    -- Now split on F.card = 4 vs F.card = 3 (since F.card <= 4 and BwB.card <= 2 and sum = 5)
    by_cases hF4 : F.card = 4
    · -- Every vertex in P1, P2, P3 appears in 2 blocks of F -> NO A ∉ F can have |A ∩ S6| >= 2!
      have hno2_S6 : ∀ A ∈ mkL4 L, A ∉ F → (A ∩ S6).card ≤ 1 := by
        intro A hA hAnF
        by_contra h2ge
        have h2 : 2 ≤ (A ∩ S6).card := by omega
        -- Since |A ∩ Pk| <= 1 for each k, A hits two distinct Pk's (say Pi and Pj)!
        have hhits : ∀ (Pi Pj : Block13), (Pi = P1 ∨ Pi = P2 ∨ Pi = P3) → (Pj = P1 ∨ Pj = P2 ∨ Pj = P3) →
            Disjoint Pi Pj → Pi.card = 2 → Pj.card = 2 →
            (A ∩ Pi).Nonempty → (A ∩ Pj).Nonempty → False := by
          intro Pi Pj hPi hPj hdij hPic hPjc ⟨u, hu⟩ ⟨v, hv⟩
          obtain ⟨huA, huPi⟩ := mem_inter.mp hu; obtain ⟨hvA, hvPj⟩ := mem_inter.mp hv
          -- In F (card 4), F.filter (u ∈ ·) has card >= 2 (actually = 2, since card_le_2 for the other vertex of Pi)!
          have hPi_other : ∃ u' ∈ Pi, u' ≠ u ∧ Pi = {u, u'} := by
            have h1 : (Pi.erase u).card = 1 := by rw [card_erase_of_mem huPi, hPic]
            obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp h1
            have hu'E : u' ∈ Pi.erase u := hu'.symm ▸ mem_singleton_self u'
            exact ⟨u', (mem_erase.mp hu'E).2, (mem_erase.mp hu'E).1, by rw [← insert_erase huPi, hu']⟩
          obtain ⟨u', hu'Pi, hu'u, hPieq⟩ := hPi_other
          have hFu_ge2 : 2 ≤ (F.filter fun d => u ∈ d).card := by
            have hFu'_le2 : (F.filter fun d => u' ∈ d).card ≤ 2 := by
              -- Blocks containing u' are pairwise disjoint on Pj (size 2)!
              classical
              let g : Block13 → Fin 13 := fun d => if h : (d ∩ Pj).Nonempty then h.choose else 0
              have hFhit_j : ∀ d ∈ F, (d ∩ Pj).Nonempty := fun d hd => by
                rcases hPj with rfl|rfl|rfl
                · exact (hF_hit d hd).1
                · exact (hF_hit d hd).2.1
                · exact (hF_hit d hd).2.2
              have hg_mem : ∀ d ∈ F.filter (fun d => u' ∈ d), g d ∈ Pj := fun d hd => by
                have hdF := (mem_filter.mp hd).1
                simp only [g, dif_pos (hFhit_j d hdF)]; exact (mem_inter.mp (hFhit_j d hdF).choose_spec).2
              have hg_inj : Set.InjOn g ↑(F.filter fun d => u' ∈ d) := by
                intro d1 hd1 d2 hd2 heq; by_contra hne
                obtain ⟨hd1F, hu'1⟩ := mem_filter.mp hd1; obtain ⟨hd2F, hu'2⟩ := mem_filter.mp hd2
                have h1j := (hFhit_j d1 hd1F).choose_spec; have h2j := (hFhit_j d2 hd2F).choose_spec
                have he : (hFhit_j d1 hd1F).choose = (hFhit_j d2 hd2F).choose := by
                  simp only [g, dif_pos (hFhit_j d1 hd1F), dif_pos (hFhit_j d2 hd2F)] at heq; exact heq
                have hne_u' : u' ≠ (hFhit_j d1 hd1F).choose := fun h => Finset.disjoint_left.mp hdij hu'Pi (h ▸ (mem_inter.mp h1j).2)
                have hsub : ({u', (hFhit_j d1 hd1F).choose} : Block13) ⊆ d1 ∩ d2 :=
                  insert_subset (mem_inter.mpr ⟨hu'1, hu'2⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1j).1, he ▸ (mem_inter.mp h2j).1⟩))
                have := card_le_card hsub; rw [card_pair hne_u'] at this
                have := hlin4 d1 (hBs_sub (mem_filter.mp hd1F).1) d2 (hBs_sub (mem_filter.mp hd2F).1) hne; omega
              have := card_le_card (Finset.image_subset_iff.mpr hg_mem)
              rw [card_image_of_injOn hg_inj, hPjc] at this; exact this
            have hcov_F : F ⊆ (F.filter fun d => u ∈ d) ∪ (F.filter fun d => u' ∈ d) := fun d hd => by
              have hhit_i : (d ∩ Pi).Nonempty := by
                rcases hPi with rfl|rfl|rfl
                · exact (hF_hit d hd).1
                · exact (hF_hit d hd).2.1
                · exact (hF_hit d hd).2.2
              obtain ⟨z, hz⟩ := hhit_i; obtain ⟨hzd, hzPi⟩ := mem_inter.mp hz
              rw [hPieq] at hzPi; simp only [mem_insert, mem_singleton] at hzPi
              rcases hzPi with rfl | rfl
              · exact mem_union_left _ (mem_filter.mpr ⟨hd, hzd⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hd, hzd⟩)
            have := le_trans (card_le_card hcov_F) (card_union_le _ _); omega
          obtain ⟨d1, hd1⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun d => u ∈ d).card)
          obtain ⟨d2, hd2, hd21⟩ := Finset.exists_mem_ne (by omega : 1 < (F.filter fun d => u ∈ d).card) d1
          obtain ⟨hd1F, hu1⟩ := mem_filter.mp hd1; obtain ⟨hd2F, hu2⟩ := mem_filter.mp hd2
          have hFhit_j : ∀ d ∈ F, (d ∩ Pj).Nonempty := fun d hd => by
            rcases hPj with rfl|rfl|rfl
            · exact (hF_hit d hd).1
            · exact (hF_hit d hd).2.1
            · exact (hF_hit d hd).2.2
          have hdisj := trans3_deg2_blocks_pair hPjc hdij hd21.symm
            (hlin4 d1 (hBs_sub (mem_filter.mp hd1F).1) d2 (hBs_sub (mem_filter.mp hd2F).1) hd21.symm)
            huPi hu1 hu2 (hFhit_j d1 hd1F) (hFhit_j d2 hd2F)
            (hlin4 A hA d1 (hBs_sub (mem_filter.mp hd1F).1) (fun h => hAnF (h ▸ hd1F)))
            (hlin4 A hA d2 (hBs_sub (mem_filter.mp hd2F).1) (fun h => hAnF (h ▸ hd2F)))
            huA
          exact Finset.disjoint_left.mp hdisj hvA hvPj
        have hle := hA_le1_Pk A hA
        have hsub : A ∩ S6 ⊆ (A ∩ P1) ∪ (A ∩ P2) ∪ (A ∩ P3) := fun u hu => by
          obtain ⟨huA, huS⟩ := mem_inter.mp hu; simp only [S6, mem_union] at huS
          rcases huS with (h|h)|h
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨huA, h⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨huA, h⟩))
          · exact mem_union_right _ (mem_inter.mpr ⟨huA, h⟩)
        have hc_sum := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
        by_cases hp1 : (A ∩ P1).Nonempty
        · by_cases hp2 : (A ∩ P2).Nonempty
          · exact hhits P1 P2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hd12 hc1 hc2 hp1 hp2
          · by_cases hp3 : (A ∩ P3).Nonempty
            · exact hhits P1 P3 (Or.inl rfl) (Or.inr (Or.inr rfl)) hd13 hc1 hc3 hp1 hp3
            · rw [not_nonempty_iff_eq_empty] at hp2 hp3; rw [hp2, hp3, card_empty] at hc_sum; omega
        · by_cases hp2 : (A ∩ P2).Nonempty
          · by_cases hp3 : (A ∩ P3).Nonempty
            · exact hhits P2 P3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hd23 hc2 hc3 hp2 hp3
            · rw [not_nonempty_iff_eq_empty] at hp1 hp3; rw [hp1, hp3, card_empty] at hc_sum; omega
          · rw [not_nonempty_iff_eq_empty] at hp1 hp2; rw [hp1, hp2, card_empty] at hc_sum; omega
      have hA1nF : A1 ∉ F := fun h => hA1n (mem_filter.mp h).1
      have hA2nF : A2 ∉ F := fun h => hA2n (mem_filter.mp h).1
      have hBwB1 : BwB.card = 1 := by omega
      obtain ⟨d0, hd0_eq⟩ := Finset.card_eq_one.mp hBwB1
      have hd0M : d0 ∈ BwB := hd0_eq.symm ▸ mem_singleton_self d0
      obtain ⟨hd0B, hwd0⟩ := mem_filter.mp hd0M
      by_cases hwA1 : w ∈ A1
      · have h3 := (h2w_cover A1 d0 hA1 (hBs_sub hd0B) (fun h => hA1n (h ▸ hd0B)) hwA1 hwd0).2
          A2 hA2 hdisjA.symm (fun h => hA2n (h ▸ hd0B))
        have := hno2_S6 A2 hA2 hA2nF; omega
      · by_cases hwA2 : w ∈ A2
        · have h3 := (h2w_cover A2 d0 hA2 (hBs_sub hd0B) (fun h => hA2n (h ▸ hd0B)) hwA2 hwd0).2
            A1 hA1 hdisjA (fun h => hA1n (h ▸ hd0B))
          have := hno2_S6 A1 hA1 hA1nF; omega
        · -- Neither A1 nor A2 contains w, so A1 ∪ A2 hits P1, P2, P3 -> |A1 ∩ S6| + |A2 ∩ S6| >= 3!
          have hhit_Pk : ∀ t ∈ ({t1, t2, t3} : Finset Block13), ((A1 ∩ t).Nonempty ∨ (A2 ∩ t).Nonempty) →
              ((A1 ∩ t.erase w).Nonempty ∨ (A2 ∩ t.erase w).Nonempty) := by
            intro t _ h
            rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
            · obtain ⟨hu1, hut⟩ := mem_inter.mp hu
              exact Or.inl ⟨u, mem_inter.mpr ⟨hu1, mem_erase.mpr ⟨fun h => hwA1 (h ▸ hu1), hut⟩⟩⟩
            · obtain ⟨hu2, hut⟩ := mem_inter.mp hu
              exact Or.inr ⟨u, mem_inter.mpr ⟨hu2, mem_erase.mpr ⟨fun h => hwA2 (h ▸ hu2), hut⟩⟩⟩
          have hp1 := hhit_Pk t1 (by simp) hA_hit.1
          have hp2 := hhit_Pk t2 (by simp) hA_hit.2.1
          have hp3 := hhit_Pk t3 (by simp) hA_hit.2.2
          have h3 : 3 ≤ ((A1 ∪ A2) ∩ S6).card := by
            have hp_ex : ∀ (Pk : Block13), ((A1 ∩ Pk).Nonempty ∨ (A2 ∩ Pk).Nonempty) → ∃ u ∈ (A1 ∪ A2) ∩ Pk, True := by
              intro Pk h; rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
              · exact ⟨u, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩, trivial⟩
              · exact ⟨u, mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩, trivial⟩
            obtain ⟨u1, hu1, _⟩ := hp_ex P1 hp1; obtain ⟨u2, hu2, _⟩ := hp_ex P2 hp2; obtain ⟨u3, hu3, _⟩ := hp_ex P3 hp3
            have h12' : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hd12 (mem_inter.mp hu1).2 (h ▸ (mem_inter.mp hu2).2)
            have h13' : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hd13 (mem_inter.mp hu1).2 (h ▸ (mem_inter.mp hu3).2)
            have h23' : u2 ≠ u3 := fun h => Finset.disjoint_left.mp hd23 (mem_inter.mp hu2).2 (h ▸ (mem_inter.mp hu3).2)
            have hsub : ({u1, u2, u3} : Block13) ⊆ (A1 ∪ A2) ∩ S6 :=
              insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu1).1, by simp [S6, (mem_inter.mp hu1).2]⟩)
                (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu2).1, by simp [S6, (mem_inter.mp hu2).2]⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu3).1, by simp [S6, (mem_inter.mp hu3).2]⟩)))
            have := card_le_card hsub; rw [card_insert_of_notMem (by simp [h12', h13']), card_pair h23'] at this; exact this
          have hsubU : (A1 ∪ A2) ∩ S6 ⊆ (A1 ∩ S6) ∪ (A2 ∩ S6) := fun u hu => by
            obtain ⟨hu12, huS⟩ := mem_inter.mp hu
            rcases mem_union.mp hu12 with h | h
            · exact mem_union_left _ (mem_inter.mpr ⟨h, huS⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨h, huS⟩)
          have hle := le_trans (card_le_card hsubU) (card_union_le _ _)
          have h1' := hno2_S6 A1 hA1 hA1nF; have h2' := hno2_S6 A2 hA2 hA2nF; omega
    · -- F.card = 3, BwB.card = 2!
      have hF3 : F.card = 3 := by omega
      have hBwB2 : BwB.card = 2 := by omega
      obtain ⟨d1, d2, hd12_ne, hBwB_eq⟩ := Finset.card_eq_two.mp hBwB2
      have hd1M : d1 ∈ BwB := by rw [hBwB_eq]; simp
      have hd2M : d2 ∈ BwB := by rw [hBwB_eq]; simp
      obtain ⟨hd1B, hwd1⟩ := mem_filter.mp hd1M; obtain ⟨hd2B, hwd2⟩ := mem_filter.mp hd2M
      -- Since mkD4 L w <= 2 and d1, d2 ∈ BwB, neither A1 nor A2 contains w!
      have hwnA : ∀ A ∈ mkL4 L, A ∉ Bs → w ∉ A := fun A hA hAnB hwA => by
        have hsub : ({A, d1, d2} : Finset Block13) ⊆ L.filter (fun d => d.card = 4 ∧ w ∈ d) :=
          insert_subset (mem_filter.mpr ⟨(mem_filter.mp hA).1, (mem_filter.mp hA).2, hwA⟩)
            (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (hBs_sub hd1B)).1, (mem_filter.mp (hBs_sub hd1B)).2, hwd1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (hBs_sub hd2B)).1, (mem_filter.mp (hBs_sub hd2B)).2, hwd2⟩)))
        have hc3 : ({A, d1, d2} : Finset Block13).card = 3 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (rfl|rfl); exact hAnB hd1B; exact hAnB hd2B), card_pair hd12_ne]
        have h3le : 3 ≤ mkD4 L w := hc3 ▸ card_le_card hsub
        omega
      have hA1_2 := (h2w_cover d1 d2 (hBs_sub hd1B) (hBs_sub hd2B) hd12_ne hwd1 hwd2).1 A1 hA1
        (fun h => hA1n (h ▸ hd1B)) (fun h => hA1n (h ▸ hd2B)) (hwnA A1 hA1 hA1n)
      have hA2_2 := (h2w_cover d1 d2 (hBs_sub hd1B) (hBs_sub hd2B) hd12_ne hwd1 hwd2).1 A2 hA2
        (fun h => hA2n (h ▸ hd1B)) (fun h => hA2n (h ▸ hd2B)) (hwnA A2 hA2 hA2n)
      -- In each P_k (card 2), since F has card 3, some u_k ∈ P_k is in >= 2 blocks of F!
      have hex_deg2 : ∀ (Pk : Block13), Pk.card = 2 → (∀ d ∈ F, (d ∩ Pk).Nonempty) →
          ∃ u ∈ Pk, 2 ≤ (F.filter fun d => u ∈ d).card := by
        intro Pk hPk hhit
        obtain ⟨u, v, huv, hPeq⟩ := Finset.card_eq_two.mp hPk
        have hcov : F ⊆ (F.filter fun d => u ∈ d) ∪ (F.filter fun d => v ∈ d) := fun d hd => by
          obtain ⟨z, hz⟩ := hhit d hd; obtain ⟨hzd, hzP⟩ := mem_inter.mp hz
          rw [hPeq] at hzP; simp only [mem_insert, mem_singleton] at hzP
          rcases hzP with rfl | rfl
          · exact mem_union_left _ (mem_filter.mpr ⟨hd, hzd⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hd, hzd⟩)
        have hle := le_trans (card_le_card hcov) (card_union_le _ _)
        by_cases hu2 : 2 ≤ (F.filter fun d => u ∈ d).card
        · exact ⟨u, hPeq.symm ▸ by simp, hu2⟩
        · exact ⟨v, hPeq.symm ▸ by simp, by omega⟩
      obtain ⟨u1, hu1P, hu1_2⟩ := hex_deg2 P1 hc1 (fun d hd => (hF_hit d hd).1)
      obtain ⟨u2, hu2P, hu2_2⟩ := hex_deg2 P2 hc2 (fun d hd => (hF_hit d hd).2.1)
      obtain ⟨u3, hu3P, hu3_2⟩ := hex_deg2 P3 hc3 (fun d hd => (hF_hit d hd).2.2)
      -- Any A ∈ {A1, A2} has |A ∩ S6| >= 2, so A CANNOT contain u1, u2, or u3!
      have hnot_u : ∀ A ∈ mkL4 L, A ∉ Bs → 2 ≤ (A ∩ S6).card → u1 ∉ A ∧ u2 ∉ A ∧ u3 ∉ A := by
        intro A hA hAnB hA2s
        have hle := hA_le1_Pk A hA
        have hkill_u : ∀ (Pi Pj Pl : Block13), S6 = Pi ∪ Pj ∪ Pl →
            Disjoint Pi Pj → Disjoint Pi Pl → Pj.card = 2 → Pl.card = 2 →
            (A ∩ Pi).card ≤ 1 →
            (∀ d ∈ F, (d ∩ Pj).Nonempty) → (∀ d ∈ F, (d ∩ Pl).Nonempty) →
            ∀ u ∈ Pi, 2 ≤ (F.filter fun d => u ∈ d).card → u ∉ A := by
          intro Pi Pj Pl hS6e hdij hdil hPjc hPlc hAi1 hFj hFl u huPi hu2 huA
          obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun d => u ∈ d).card)
          obtain ⟨e2, he2, he21⟩ := Finset.exists_mem_ne (by omega : 1 < (F.filter fun d => u ∈ d).card) e1
          obtain ⟨he1F, hue1⟩ := mem_filter.mp he1; obtain ⟨he2F, hue2⟩ := mem_filter.mp he2
          have hdj := trans3_deg2_blocks_pair hPjc hdij he21.symm
            (hlin4 e1 (hBs_sub (mem_filter.mp he1F).1) e2 (hBs_sub (mem_filter.mp he2F).1) he21.symm)
            huPi hue1 hue2 (hFj e1 he1F) (hFj e2 he2F)
            (hlin4 A hA e1 (hBs_sub (mem_filter.mp he1F).1) (fun h => hAnB (h ▸ (mem_filter.mp he1F).1)))
            (hlin4 A hA e2 (hBs_sub (mem_filter.mp he2F).1) (fun h => hAnB (h ▸ (mem_filter.mp he2F).1))) huA
          have hdl := trans3_deg2_blocks_pair hPlc hdil he21.symm
            (hlin4 e1 (hBs_sub (mem_filter.mp he1F).1) e2 (hBs_sub (mem_filter.mp he2F).1) he21.symm)
            huPi hue1 hue2 (hFl e1 he1F) (hFl e2 he2F)
            (hlin4 A hA e1 (hBs_sub (mem_filter.mp he1F).1) (fun h => hAnB (h ▸ (mem_filter.mp he1F).1)))
            (hlin4 A hA e2 (hBs_sub (mem_filter.mp he2F).1) (fun h => hAnB (h ▸ (mem_filter.mp he2F).1))) huA
          have hsub : A ∩ S6 ⊆ A ∩ Pi := fun z hz => by
            obtain ⟨hzA, hzS⟩ := mem_inter.mp hz; rw [hS6e] at hzS; simp only [mem_union] at hzS
            rcases hzS with (h|h)|h
            · exact mem_inter.mpr ⟨hzA, h⟩
            · exact absurd h (Finset.disjoint_left.mp hdj hzA)
            · exact absurd h (Finset.disjoint_left.mp hdl hzA)
          have := card_le_card hsub; omega
        refine ⟨hkill_u P1 P2 P3 rfl hd12 hd13 hc2 hc3 hle.1 (fun d hd => (hF_hit d hd).2.1) (fun d hd => (hF_hit d hd).2.2) u1 hu1P hu1_2,
          hkill_u P2 P1 P3 (by simp only [S6]; ext k; simp [or_left_comm]) hd12.symm hd23 hc1 hc3 hle.2.1 (fun d hd => (hF_hit d hd).1) (fun d hd => (hF_hit d hd).2.2) u2 hu2P hu2_2,
          hkill_u P3 P1 P2 (by simp only [S6]; ext k; simp [or_comm, or_assoc]) hd13.symm hd23.symm hc1 hc2 hle.2.2 (fun d hd => (hF_hit d hd).1) (fun d hd => (hF_hit d hd).2.1) u3 hu3P hu3_2⟩
      have hnu1 := hnot_u A1 hA1 hA1n hA1_2
      have hnu2 := hnot_u A2 hA2 hA2n hA2_2
      have h12u : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hd12 hu1P (h ▸ hu2P)
      have h13u : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hd13 hu1P (h ▸ hu3P)
      have h23u : u2 ≠ u3 := fun h => Finset.disjoint_left.mp hd23 hu2P (h ▸ hu3P)
      have hsub : (A1 ∩ S6) ∪ (A2 ∩ S6) ⊆ S6 \ {u1, u2, u3} := fun z hz => by
        rcases mem_union.mp hz with h | h
        · obtain ⟨h1, hS⟩ := mem_inter.mp h
          exact mem_sdiff.mpr ⟨hS, by simp only [mem_insert, mem_singleton]; rintro (rfl|rfl|rfl); exact hnu1.1 h1; exact hnu1.2.1 h1; exact hnu1.2.2 h1⟩
        · obtain ⟨h2, hS⟩ := mem_inter.mp h
          exact mem_sdiff.mpr ⟨hS, by simp only [mem_insert, mem_singleton]; rintro (rfl|rfl|rfl); exact hnu2.1 h2; exact hnu2.2.1 h2; exact hnu2.2.2 h2⟩
      have hdisj12 : Disjoint (A1 ∩ S6) (A2 ∩ S6) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hdisjA (mem_inter.mp h1).1 (mem_inter.mp h2).1
      have hsubU3 : ({u1, u2, u3} : Block13) ⊆ S6 :=
        insert_subset (by simp [S6, hu1P]) (insert_subset (by simp [S6, hu2P]) (singleton_subset_iff.mpr (by simp [S6, hu3P])))
      have hsd3 : (S6 \ {u1, u2, u3}).card = 3 := by
        have hsp := card_sdiff_add_card_inter S6 {u1, u2, u3}
        rw [Finset.inter_eq_right.mpr hsubU3, hS6c, card_insert_of_notMem (by simp [h12u, h13u]), card_pair h23u] at hsp; omega
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj12, hsd3] at hle; omega
  · -- Triangle: t1={a,b,x}, t2={a,c,y}, t3={b,c,z}! Every d ∈ Bs contains one of 4 pairs {a,z},{b,y},{c,x},{x,y}!
    let f : Block13 → Fin 4 := fun d =>
      if a ∈ d then 0 else if b ∈ d then 1 else if c ∈ d then 2 else 3
    have hf_pair : ∀ d ∈ Bs,
        (f d = 0 → a ∈ d ∧ z ∈ d) ∧ (f d = 1 → b ∈ d ∧ y ∈ d) ∧
        (f d = 2 → c ∈ d ∧ x ∈ d) ∧ (f d = 3 → x ∈ d ∧ y ∈ d) := by
      intro d hd
      obtain ⟨h1, h2, h3⟩ := hBs_hit d hd
      have hne1 : (d ∩ t1).card ≤ 1 := hlin d (mem_filter.mp (hBs_sub hd)).1 t1 (mem_filter.mp ht1).1 (h4_ne_3 d (hBs_sub hd) t1 ht1)
      have hne2 : (d ∩ t2).card ≤ 1 := hlin d (mem_filter.mp (hBs_sub hd)).1 t2 (mem_filter.mp ht2).1 (h4_ne_3 d (hBs_sub hd) t2 ht2)
      have hne3 : (d ∩ t3).card ≤ 1 := hlin d (mem_filter.mp (hBs_sub hd)).1 t3 (mem_filter.mp ht3).1 (h4_ne_3 d (hBs_sub hd) t3 ht3)
      have hmiss : ∀ u v : Fin 13, u ≠ v → ∀ t : Block13, (d ∩ t).card ≤ 1 → u ∈ t → v ∈ t → u ∈ d → v ∉ d :=
        fun u v huv t hle hut hvt hud hvd => by
          have hsub : ({u, v} : Block13) ⊆ d ∩ t := insert_subset (mem_inter.mpr ⟨hud, hut⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvd, hvt⟩))
          have := card_le_card hsub; rw [card_pair huv] at this; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hf0
        have ha : a ∈ d := by by_contra hn; simp [f, hn] at hf0; split_ifs at hf0 <;> simp at hf0
        have hnb : b ∉ d := hmiss a b hab t1 hne1 (ht1e.symm ▸ by simp) (ht1e.symm ▸ by simp) ha
        have hnc : c ∉ d := hmiss a c hac t2 hne2 (ht2e.symm ▸ by simp) (ht2e.symm ▸ by simp) ha
        obtain ⟨u, hu⟩ := h3; obtain ⟨hud, hu3⟩ := mem_inter.mp hu
        rw [ht3e] at hu3; simp only [mem_insert, mem_singleton] at hu3
        rcases hu3 with rfl|rfl|rfl; exact absurd hud hnb; exact absurd hud hnc; exact ⟨ha, hud⟩
      · intro hf1
        have hna : a ∉ d := by intro h; simp [f, h] at hf1
        have hb : b ∈ d := by by_contra hn; simp [f, hna, hn] at hf1; split_ifs at hf1 <;> simp at hf1
        have hnc : c ∉ d := hmiss b c hbc t3 hne3 (ht3e.symm ▸ by simp) (ht3e.symm ▸ by simp) hb
        obtain ⟨u, hu⟩ := h2; obtain ⟨hud, hu2⟩ := mem_inter.mp hu
        rw [ht2e] at hu2; simp only [mem_insert, mem_singleton] at hu2
        rcases hu2 with rfl|rfl|rfl; exact absurd hud hna; exact absurd hud hnc; exact ⟨hb, hud⟩
      · intro hf2
        have hna : a ∉ d := by intro h; simp [f, h] at hf2
        have hnb : b ∉ d := by intro h; simp [f, hna, h] at hf2
        have hc : c ∈ d := by by_contra hn; simp [f, hna, hnb, hn] at hf2
        obtain ⟨u, hu⟩ := h1; obtain ⟨hud, hu1⟩ := mem_inter.mp hu
        rw [ht1e] at hu1; simp only [mem_insert, mem_singleton] at hu1
        rcases hu1 with rfl|rfl|rfl; exact absurd hud hna; exact absurd hud hnb; exact ⟨hc, hud⟩
      · intro hf3
        have hna : a ∉ d := by intro h; simp [f, h] at hf3
        have hnb : b ∉ d := by intro h; simp [f, hna, h] at hf3
        have hnc : c ∉ d := by intro h; simp [f, hna, hnb, h] at hf3
        obtain ⟨u1, hu1⟩ := h1; obtain ⟨hu1d, hu1t⟩ := mem_inter.mp hu1
        rw [ht1e] at hu1t; simp only [mem_insert, mem_singleton] at hu1t
        have hx : x ∈ d := by rcases hu1t with rfl|rfl|rfl; exact absurd hu1d hna; exact absurd hu1d hnb; exact hu1d
        obtain ⟨u2, hu2⟩ := h2; obtain ⟨hu2d, hu2t⟩ := mem_inter.mp hu2
        rw [ht2e] at hu2t; simp only [mem_insert, mem_singleton] at hu2t
        have hy : y ∈ d := by rcases hu2t with rfl|rfl|rfl; exact absurd hu2d hna; exact absurd hu2d hnc; exact hu2d
        exact ⟨hx, hy⟩
    have hf_inj : Set.InjOn f ↑Bs := by
      intro d1 hd1 d2 hd2 heq; by_contra hne
      have hle := hlin4 d1 (hBs_sub hd1) d2 (hBs_sub hd2) hne
      have hkill : ∀ u v : Fin 13, u ≠ v → u ∈ d1 → v ∈ d1 → u ∈ d2 → v ∈ d2 → False := fun u v huv h1u h1v h2u h2v => by
        have hsub : ({u, v} : Block13) ⊆ d1 ∩ d2 := insert_subset (mem_inter.mpr ⟨h1u, h2u⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1v, h2v⟩))
        have := card_le_card hsub; rw [card_pair huv] at this; omega
      have hp1 := hf_pair d1 hd1; have hp2 := hf_pair d2 hd2
      match h : f d1 with
      | 0 => have h1' := hp1.1 h; have h2' := hp2.1 (heq.symm.trans h); exact hkill a z haz h1'.1 h1'.2 h2'.1 h2'.2
      | 1 => have h1' := hp1.2.1 h; have h2' := hp2.2.1 (heq.symm.trans h); exact hkill b y hby h1'.1 h1'.2 h2'.1 h2'.2
      | 2 => have h1' := hp1.2.2.1 h; have h2' := hp2.2.2.1 (heq.symm.trans h); exact hkill c x hcx h1'.1 h1'.2 h2'.1 h2'.2
      | 3 => have h1' := hp1.2.2.2 h; have h2' := hp2.2.2.2 (heq.symm.trans h); exact hkill x y hxy h1'.1 h1'.2 h2'.1 h2'.2
    have hle4 := card_le_univ (Bs.image f)
    rw [card_image_of_injOn hf_inj, hBs_card, Fintype.card_fin] at hle4; omega


/- Shared triangle hitting bound: any family G ⊆ L \ {t1,t2,t3} hitting a triangle has card <= 4! -/
private lemma tri_hit_card_le4 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b c x y z : Fin 13}
    (hab : a ≠ b) (hac : a ≠ c) (haz : a ≠ z) (hbc : b ≠ c) (hby : b ≠ y) (hcx : c ≠ x) (hxy : x ≠ y)
    {t1 t2 t3 : Block13} (ht1L : t1 ∈ L) (ht2L : t2 ∈ L) (ht3L : t3 ∈ L)
    (ht1e : t1 = {a, b, x}) (ht2e : t2 = {a, c, y}) (ht3e : t3 = {b, c, z})
    {G : Finset Block13} (hGL : G ⊆ L) (hn1 : t1 ∉ G) (hn2 : t2 ∉ G) (hn3 : t3 ∉ G)
    (hhit : ∀ d ∈ G, (d ∩ t1).Nonempty ∧ (d ∩ t2).Nonempty ∧ (d ∩ t3).Nonempty) :
    G.card ≤ 4 := by
  let f : Block13 → Fin 4 := fun d =>
    if a ∈ d then 0 else if b ∈ d then 1 else if c ∈ d then 2 else 3
  have hf_pair : ∀ d ∈ G,
      (f d = 0 → a ∈ d ∧ z ∈ d) ∧ (f d = 1 → b ∈ d ∧ y ∈ d) ∧
      (f d = 2 → c ∈ d ∧ x ∈ d) ∧ (f d = 3 → x ∈ d ∧ y ∈ d) := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hhit d hd
    have hne1 : (d ∩ t1).card ≤ 1 := hlin d (hGL hd) t1 ht1L (fun h => hn1 (h ▸ hd))
    have hne2 : (d ∩ t2).card ≤ 1 := hlin d (hGL hd) t2 ht2L (fun h => hn2 (h ▸ hd))
    have hne3 : (d ∩ t3).card ≤ 1 := hlin d (hGL hd) t3 ht3L (fun h => hn3 (h ▸ hd))
    have hmiss : ∀ u v : Fin 13, u ≠ v → ∀ t : Block13, (d ∩ t).card ≤ 1 → u ∈ t → v ∈ t → u ∈ d → v ∉ d :=
      fun u v huv t hle hut hvt hud hvd => by
        have hsub : ({u, v} : Block13) ⊆ d ∩ t := insert_subset (mem_inter.mpr ⟨hud, hut⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvd, hvt⟩))
        have := card_le_card hsub; rw [card_pair huv] at this; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hf0
      have ha : a ∈ d := by by_contra hn; simp [f, hn] at hf0; split_ifs at hf0 <;> simp at hf0
      have hnb : b ∉ d := hmiss a b hab t1 hne1 (ht1e.symm ▸ by simp) (ht1e.symm ▸ by simp) ha
      have hnc : c ∉ d := hmiss a c hac t2 hne2 (ht2e.symm ▸ by simp) (ht2e.symm ▸ by simp) ha
      obtain ⟨u, hu⟩ := h3; obtain ⟨hud, hu3⟩ := mem_inter.mp hu
      rw [ht3e] at hu3; simp only [mem_insert, mem_singleton] at hu3
      rcases hu3 with rfl|rfl|rfl; exact absurd hud hnb; exact absurd hud hnc; exact ⟨ha, hud⟩
    · intro hf1
      have hna : a ∉ d := by intro h; simp [f, h] at hf1
      have hb : b ∈ d := by by_contra hn; simp [f, hna, hn] at hf1; split_ifs at hf1 <;> simp at hf1
      have hnc : c ∉ d := hmiss b c hbc t3 hne3 (ht3e.symm ▸ by simp) (ht3e.symm ▸ by simp) hb
      obtain ⟨u, hu⟩ := h2; obtain ⟨hud, hu2⟩ := mem_inter.mp hu
      rw [ht2e] at hu2; simp only [mem_insert, mem_singleton] at hu2
      rcases hu2 with rfl|rfl|rfl; exact absurd hud hna; exact absurd hud hnc; exact ⟨hb, hud⟩
    · intro hf2
      have hna : a ∉ d := by intro h; simp [f, h] at hf2
      have hnb : b ∉ d := by intro h; simp [f, hna, h] at hf2
      have hc : c ∈ d := by by_contra hn; simp [f, hna, hnb, hn] at hf2
      obtain ⟨u, hu⟩ := h1; obtain ⟨hud, hu1⟩ := mem_inter.mp hu
      rw [ht1e] at hu1; simp only [mem_insert, mem_singleton] at hu1
      rcases hu1 with rfl|rfl|rfl; exact absurd hud hna; exact absurd hud hnb; exact ⟨hc, hud⟩
    · intro hf3
      have hna : a ∉ d := by intro h; simp [f, h] at hf3
      have hnb : b ∉ d := by intro h; simp [f, hna, h] at hf3
      have hnc : c ∉ d := by intro h; simp [f, hna, hnb, h] at hf3
      obtain ⟨u1, hu1⟩ := h1; obtain ⟨hu1d, hu1t⟩ := mem_inter.mp hu1
      rw [ht1e] at hu1t; simp only [mem_insert, mem_singleton] at hu1t
      have hx : x ∈ d := by rcases hu1t with rfl|rfl|rfl; exact absurd hu1d hna; exact absurd hu1d hnb; exact hu1d
      obtain ⟨u2, hu2⟩ := h2; obtain ⟨hu2d, hu2t⟩ := mem_inter.mp hu2
      rw [ht2e] at hu2t; simp only [mem_insert, mem_singleton] at hu2t
      have hy : y ∈ d := by rcases hu2t with rfl|rfl|rfl; exact absurd hu2d hna; exact absurd hu2d hnc; exact hu2d
      exact ⟨hx, hy⟩
  have hf_inj : Set.InjOn f ↑G := by
    intro d1 hd1 d2 hd2 heq; by_contra hne
    have hle := hlin d1 (hGL hd1) d2 (hGL hd2) hne
    have hkill : ∀ u v : Fin 13, u ≠ v → u ∈ d1 → v ∈ d1 → u ∈ d2 → v ∈ d2 → False := fun u v huv h1u h1v h2u h2v => by
      have hsub : ({u, v} : Block13) ⊆ d1 ∩ d2 := insert_subset (mem_inter.mpr ⟨h1u, h2u⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1v, h2v⟩))
      have := card_le_card hsub; rw [card_pair huv] at this; omega
    have hp1 := hf_pair d1 hd1; have hp2 := hf_pair d2 hd2
    match h : f d1 with
    | 0 => have h1' := hp1.1 h; have h2' := hp2.1 (heq.symm.trans h); exact hkill a z haz h1'.1 h1'.2 h2'.1 h2'.2
    | 1 => have h1' := hp1.2.1 h; have h2' := hp2.2.1 (heq.symm.trans h); exact hkill b y hby h1'.1 h1'.2 h2'.1 h2'.2
    | 2 => have h1' := hp1.2.2.1 h; have h2' := hp2.2.2.1 (heq.symm.trans h); exact hkill c x hcx h1'.1 h1'.2 h2'.1 h2'.2
    | 3 => have h1' := hp1.2.2.2 h; have h2' := hp2.2.2.2 (heq.symm.trans h); exact hkill x y hxy h1'.1 h1'.2 h2'.1 h2'.2
  have hle4 := card_le_univ (G.image f)
  rw [card_image_of_injOn hf_inj, Fintype.card_fin] at hle4; exact hle4

/- Helper: if t ∈ mkT3 L misses center w of star {t1,t2,t3} and hits t1,t2,t3, then t ⊆ P1 ∪ P2 ∪ P3,
   so NO 4-block containing w can hit t! -/
private lemma star3_trans_blocks_center {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {w : Fin 13} {t1 t2 t3 t : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L) (ht : t ∈ mkT3 L)
    (hw1 : w ∈ t1) (hw2 : w ∈ t2) (hw3 : w ∈ t3) (hwn : w ∉ t)
    (hd12 : Disjoint (t1.erase w) (t2.erase w)) (hd13 : Disjoint (t1.erase w) (t3.erase w)) (hd23 : Disjoint (t2.erase w) (t3.erase w))
    (h1 : (t ∩ t1).Nonempty) (h2 : (t ∩ t2).Nonempty) (h3 : (t ∩ t3).Nonempty) :
    (t ∩ t1.erase w).Nonempty ∧ (t ∩ t2.erase w).Nonempty ∧ (t ∩ t3.erase w).Nonempty ∧
    ∀ b ∈ mkL4 L, w ∈ b → Disjoint b t := by
  have hp1 : (t ∩ t1.erase w).Nonempty := by
    obtain ⟨u, hu⟩ := h1; obtain ⟨hut, hu1⟩ := mem_inter.mp hu
    exact ⟨u, mem_inter.mpr ⟨hut, mem_erase.mpr ⟨fun h => hwn (h ▸ hut), hu1⟩⟩⟩
  have hp2 : (t ∩ t2.erase w).Nonempty := by
    obtain ⟨u, hu⟩ := h2; obtain ⟨hut, hu2⟩ := mem_inter.mp hu
    exact ⟨u, mem_inter.mpr ⟨hut, mem_erase.mpr ⟨fun h => hwn (h ▸ hut), hu2⟩⟩⟩
  have hp3 : (t ∩ t3.erase w).Nonempty := by
    obtain ⟨u, hu⟩ := h3; obtain ⟨hut, hu3⟩ := mem_inter.mp hu
    exact ⟨u, mem_inter.mpr ⟨hut, mem_erase.mpr ⟨fun h => hwn (h ▸ hut), hu3⟩⟩⟩
  obtain ⟨u1, hu1⟩ := hp1; obtain ⟨u2, hu2⟩ := hp2; obtain ⟨u3, hu3⟩ := hp3
  have h12 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hd12 (mem_inter.mp hu1).2 (h ▸ (mem_inter.mp hu2).2)
  have h13 : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hd13 (mem_inter.mp hu1).2 (h ▸ (mem_inter.mp hu3).2)
  have h23 : u2 ≠ u3 := fun h => Finset.disjoint_left.mp hd23 (mem_inter.mp hu2).2 (h ▸ (mem_inter.mp hu3).2)
  have hteq : t = {u1, u2, u3} := (eq_of_subset_of_card_le
    (insert_subset (mem_inter.mp hu1).1 (insert_subset (mem_inter.mp hu2).1 (singleton_subset_iff.mpr (mem_inter.mp hu3).1)))
    (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, (mem_filter.mp ht).2])).symm
  refine ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩, fun b hb hwb => ?_⟩
  rw [Finset.disjoint_left]; intro z hzb hzt
  rw [hteq] at hzt; simp only [mem_insert, mem_singleton] at hzt
  have hkill : ∀ tk ∈ mkT3 L, w ∈ tk → z ∈ tk.erase w → False := fun tk htk hwk hzk => by
    have hne : b ≠ tk := fun h => by subst h; have h4 := (mem_filter.mp hb).2; have h3 := (mem_filter.mp htk).2; omega
    have hsub : ({w, z} : Block13) ⊆ b ∩ tk :=
      insert_subset (mem_inter.mpr ⟨hwb, hwk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzb, (mem_erase.mp hzk).2⟩))
    have := card_le_card hsub; rw [card_pair (mem_erase.mp hzk).1.symm] at this
    have := hlin b (mem_filter.mp hb).1 tk (mem_filter.mp htk).1 hne; omega
  rcases hzt with rfl|rfl|rfl
  · exact hkill t1 ht1 hw1 (mem_inter.mp hu1).2
  · exact hkill t2 ht2 hw2 (mem_inter.mp hu2).2
  · exact hkill t3 ht3 hw3 (mem_inter.mp hu3).2

/- Case A ¬HasK4_U1: at most 3 blocks of mkL4 L can hit all 4 triples of a K4! -/
private lemma caseA_noK4_U1 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {Bs4 : Finset Block13} (hBs4_sub : Bs4 ⊆ mkL4 L) (hBs4_c : 4 ≤ Bs4.card)
    {t1 t2 t3 t4 : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L) (ht4 : t4 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    (hi12 : (t1 ∩ t2).Nonempty) (hi13 : (t1 ∩ t3).Nonempty) (hi14 : (t1 ∩ t4).Nonempty)
    (hi23 : (t2 ∩ t3).Nonempty) (hi24 : (t2 ∩ t4).Nonempty) (hi34 : (t3 ∩ t4).Nonempty)
    (hhit : ∀ b ∈ Bs4, (b ∩ t1).Nonempty ∧ (b ∩ t2).Nonempty ∧ (b ∩ t3).Nonempty ∧ (b ∩ t4).Nonempty) :
    False := by
  have h4n3 : ∀ t ∈ mkT3 L, t ∉ Bs4 := fun t ht h => by
    have := (mem_filter.mp (hBs4_sub h)).2; have := (mem_filter.mp ht).2; omega
  rcases k3_structure hlin ht1 ht2 ht3 h12 h13 h23 hi12 hi13 hi23 with
    ⟨w, hw1, hw2, hw3, hc1, hc2, hc3, hd12, hd13, hd23⟩ |
    ⟨a, b, c, x, y, z, hab, hac, _, _, haz, hbc, _, hby, _, hcx, _, _, hxy, _, _, ht1e, ht2e, ht3e⟩
  · by_cases hw4 : w ∈ t4
    · have hdw1 := deg4_at_star4 hlin ht1 ht2 ht3 ht4 h12 h13 h14 h23 h24 h34 hw1 hw2 hw3 hw4
      have hc4 : (t4.erase w).card = 2 := by rw [card_erase_of_mem hw4, (mem_filter.mp ht4).2]
      have hd_er : ∀ ta tb : Block13, ta ∈ mkT3 L → tb ∈ mkT3 L → ta ≠ tb → w ∈ ta → w ∈ tb → Disjoint (ta.erase w) (tb.erase w) :=
        fun ta tb hta htb hne hwa hwb => Finset.disjoint_left.mpr fun u hua hub => by
          have hsub : ({w, u} : Block13) ⊆ ta ∩ tb :=
            insert_subset (mem_inter.mpr ⟨hwa, hwb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩))
          have := card_le_card hsub; rw [card_pair (mem_erase.mp hua).1.symm] at this
          have := hlin ta (mem_filter.mp hta).1 tb (mem_filter.mp htb).1 hne; omega
      let F := Bs4.filter fun d => w ∉ d
      let Bw := Bs4.filter fun d => w ∈ d
      have hsp := card_filter_add_card_filter_not (s := Bs4) (p := fun d : Block13 => w ∈ d)
      have hBw_le : Bw.card ≤ mkD4 L w := card_le_card fun d hd => by
        obtain ⟨hd4, hwd⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨(mem_filter.mp (hBs4_sub hd4)).1, (mem_filter.mp (hBs4_sub hd4)).2, hwd⟩
      have hF_le2 : F.card ≤ 2 := trans4_card_le2 hc1 hc2 hc3 hc4 hd12 hd13 (hd_er t1 t4 ht1 ht4 h14 hw1 hw4)
        hd23 (hd_er t2 t4 ht2 ht4 h24 hw2 hw4) (hd_er t3 t4 ht3 ht4 h34 hw3 hw4) F
        (fun u hu v hv => hlin u (mem_filter.mp (hBs4_sub (mem_filter.mp hu).1)).1 v (mem_filter.mp (hBs4_sub (mem_filter.mp hv).1)).1)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d (mem_filter.mp hd).1).1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hd).2 (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d (mem_filter.mp hd).1).2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hd).2 (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d (mem_filter.mp hd).1).2.2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hd).2 (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d (mem_filter.mp hd).1).2.2.2; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => (mem_filter.mp hd).2 (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
      change Bw.card + F.card = Bs4.card at hsp; omega
    · obtain ⟨hp1, hp2, _, hno_w⟩ := star3_trans_blocks_center hlin ht1 ht2 ht3 ht4 hw1 hw2 hw3 hw4 hd12 hd13 hd23
        (inter_comm t1 t4 ▸ hi14) (inter_comm t2 t4 ▸ hi24) (inter_comm t3 t4 ▸ hi34)
      have hG_le4 : (insert t4 Bs4).card ≤ 4 := trans3_card_le4 hc1 hc2 hc3 hd12 (insert t4 Bs4)
        (fun u hu v hv => hlin u (by rcases mem_insert.mp hu with rfl|h; exact (mem_filter.mp ht4).1; exact (mem_filter.mp (hBs4_sub h)).1)
          v (by rcases mem_insert.mp hv with rfl|h; exact (mem_filter.mp ht4).1; exact (mem_filter.mp (hBs4_sub h)).1))
        (fun d hd => by
          rcases mem_insert.mp hd with rfl | hdB
          · exact hp1
          · have hwn : w ∉ d := fun h => by
              obtain ⟨u4, hu4⟩ := (hhit d hdB).2.2.2
              exact Finset.disjoint_left.mp (hno_w d (hBs4_sub hdB) h) (mem_inter.mp hu4).1 (mem_inter.mp hu4).2
            obtain ⟨u, hu⟩ := (hhit d hdB).1
            exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hwn (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by
          rcases mem_insert.mp hd with rfl | hdB
          · exact hp2
          · have hwn : w ∉ d := fun h => by
              obtain ⟨u4, hu4⟩ := (hhit d hdB).2.2.2
              exact Finset.disjoint_left.mp (hno_w d (hBs4_sub hdB) h) (mem_inter.mp hu4).1 (mem_inter.mp hu4).2
            obtain ⟨u, hu⟩ := (hhit d hdB).2.1
            exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hwn (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
      rw [card_insert_of_notMem (h4n3 t4 ht4)] at hG_le4; omega
  · have hG_le4 := tri_hit_card_le4 hlin hab hac haz hbc hby hcx hxy
      (mem_filter.mp ht1).1 (mem_filter.mp ht2).1 (mem_filter.mp ht3).1 ht1e ht2e ht3e
      (G := insert t4 Bs4)
      (insert_subset (mem_filter.mp ht4).1 (Subset.trans hBs4_sub (filter_subset _ _)))
      (by simp [h14, h4n3 t1 ht1]) (by simp [h24, h4n3 t2 ht2]) (by simp [h34, h4n3 t3 ht3])
      (fun d hd => by
        rcases mem_insert.mp hd with hd4 | hdB
        · rw [hd4]; exact ⟨inter_comm t1 t4 ▸ hi14, inter_comm t2 t4 ▸ hi24, inter_comm t3 t4 ▸ hi34⟩
        · exact ⟨(hhit d hdB).1, (hhit d hdB).2.1, (hhit d hdB).2.2.1⟩)
    rw [card_insert_of_notMem (h4n3 t4 ht4)] at hG_le4; omega

/- Case A ¬HasO2: at most 2 blocks of mkL4 L can hit all 5 of {t1..t5} (K4 {t1..t4} + t5 hitting t2,t3,t4)! -/
private lemma caseA_noO2 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {Bs3 : Finset Block13} (hBs3_sub : Bs3 ⊆ mkL4 L) (hBs3_c : 3 ≤ Bs3.card)
    {t1 t2 t3 t4 t5 : Block13}
    (ht1 : t1 ∈ mkT3 L) (ht2 : t2 ∈ mkT3 L) (ht3 : t3 ∈ mkT3 L) (ht4 : t4 ∈ mkT3 L) (ht5 : t5 ∈ mkT3 L)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h15 : t1 ≠ t5)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h25 : t2 ≠ t5) (h34 : t3 ≠ t4) (h35 : t3 ≠ t5) (h45 : t4 ≠ t5)
    (hi12 : (t1 ∩ t2).Nonempty) (hi13 : (t1 ∩ t3).Nonempty) (hi14 : (t1 ∩ t4).Nonempty)
    (hi23 : (t2 ∩ t3).Nonempty) (hi24 : (t2 ∩ t4).Nonempty) (hi34 : (t3 ∩ t4).Nonempty)
    (hi52 : (t5 ∩ t2).Nonempty) (hi53 : (t5 ∩ t3).Nonempty) (hi54 : (t5 ∩ t4).Nonempty)
    (hhit : ∀ b ∈ Bs3, (b ∩ t1).Nonempty ∧ (b ∩ t2).Nonempty ∧ (b ∩ t3).Nonempty ∧ (b ∩ t4).Nonempty ∧ (b ∩ t5).Nonempty) :
    False := by
  have h4n3 : ∀ t ∈ mkT3 L, t ∉ Bs3 := fun t ht h => by
    have := (mem_filter.mp (hBs3_sub h)).2; have := (mem_filter.mp ht).2; omega
  rcases k3_structure hlin ht2 ht3 ht4 h23 h24 h34 hi23 hi24 hi34 with
    ⟨w, hw2, hw3, hw4, hc2, hc3, hc4, hd23, hd24, hd34⟩ |
    ⟨a, b, c, x, y, z, hab, hac, _, _, haz, hbc, _, hby, _, hcx, _, _, hxy, _, _, ht2e, ht3e, ht4e⟩
  · have hd_er : ∀ ta tb : Block13, ta ∈ mkT3 L → tb ∈ mkT3 L → ta ≠ tb → w ∈ ta → w ∈ tb → Disjoint (ta.erase w) (tb.erase w) :=
      fun ta tb hta htb hne hwa hwb => Finset.disjoint_left.mpr fun u hua hub => by
        have hsub : ({w, u} : Block13) ⊆ ta ∩ tb :=
          insert_subset (mem_inter.mpr ⟨hwa, hwb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩))
        have := card_le_card hsub; rw [card_pair (mem_erase.mp hua).1.symm] at this
        have := hlin ta (mem_filter.mp hta).1 tb (mem_filter.mp htb).1 hne; omega
    by_cases hw1 : w ∈ t1
    · have hno_w : ∀ d ∈ Bs3, w ∉ d := fun d hd hwd => by
        by_cases hw5 : w ∈ t5
        · have h0 := deg4_at_star5 hlin ht1 ht2 ht3 ht4 ht5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hw1 hw2 hw3 hw4 hw5
          have hmem : d ∈ L.filter (fun b => b.card = 4 ∧ w ∈ b) :=
            mem_filter.mpr ⟨(mem_filter.mp (hBs3_sub hd)).1, (mem_filter.mp (hBs3_sub hd)).2, hwd⟩
          have := Finset.card_pos.mpr ⟨d, hmem⟩; change 0 < mkD4 L w at this; omega
        · obtain ⟨_, _, _, hdisj⟩ := star3_trans_blocks_center hlin ht2 ht3 ht4 ht5 hw2 hw3 hw4 hw5 hd23 hd24 hd34 hi52 hi53 hi54
          obtain ⟨u, hu⟩ := (hhit d hd).2.2.2.2
          exact Finset.disjoint_left.mp (hdisj d (hBs3_sub hd) hwd) (mem_inter.mp hu).1 (mem_inter.mp hu).2
      have hc1 : (t1.erase w).card = 2 := by rw [card_erase_of_mem hw1, (mem_filter.mp ht1).2]
      have hle2 : Bs3.card ≤ 2 := trans4_card_le2 hc1 hc2 hc3 hc4
        (hd_er t1 t2 ht1 ht2 h12 hw1 hw2) (hd_er t1 t3 ht1 ht3 h13 hw1 hw3) (hd_er t1 t4 ht1 ht4 h14 hw1 hw4)
        hd23 hd24 hd34 Bs3 (fun u hu v hv => hlin u (mem_filter.mp (hBs3_sub hu)).1 v (mem_filter.mp (hBs3_sub hv)).1)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.2.2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
      omega
    · obtain ⟨hp12, hp13, _, hdisj1⟩ := star3_trans_blocks_center hlin ht2 ht3 ht4 ht1 hw2 hw3 hw4 hw1 hd23 hd24 hd34 hi12 hi13 hi14
      have hno_w : ∀ d ∈ Bs3, w ∉ d := fun d hd hwd => by
        obtain ⟨u, hu⟩ := (hhit d hd).1
        exact Finset.disjoint_left.mp (hdisj1 d (hBs3_sub hd) hwd) (mem_inter.mp hu).1 (mem_inter.mp hu).2
      by_cases hw5 : w ∈ t5
      · have hc5 : (t5.erase w).card = 2 := by rw [card_erase_of_mem hw5, (mem_filter.mp ht5).2]
        have hle2 : Bs3.card ≤ 2 := trans4_card_le2 hc5 hc2 hc3 hc4
          (hd_er t5 t2 ht5 ht2 h25.symm hw5 hw2) (hd_er t5 t3 ht5 ht3 h35.symm hw5 hw3) (hd_er t5 t4 ht5 ht4 h45.symm hw5 hw4)
          hd23 hd24 hd34 Bs3 (fun u hu v hv => hlin u (mem_filter.mp (hBs3_sub hu)).1 v (mem_filter.mp (hBs3_sub hv)).1)
          (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.2.2.2; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
          (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
          (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
          (fun d hd => by obtain ⟨u, hu⟩ := (hhit d hd).2.2.2.1; exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hd (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        omega
      · obtain ⟨hp52, hp53, _, _⟩ := star3_trans_blocks_center hlin ht2 ht3 ht4 ht5 hw2 hw3 hw4 hw5 hd23 hd24 hd34 hi52 hi53 hi54
        have hG_le4 : (insert t1 (insert t5 Bs3)).card ≤ 4 := trans3_card_le4 hc2 hc3 hc4 hd23 (insert t1 (insert t5 Bs3))
          (fun u hu v hv => hlin u (by rcases mem_insert.mp hu with rfl|hu'; exact (mem_filter.mp ht1).1; rcases mem_insert.mp hu' with rfl|h; exact (mem_filter.mp ht5).1; exact (mem_filter.mp (hBs3_sub h)).1)
            v (by rcases mem_insert.mp hv with rfl|hv'; exact (mem_filter.mp ht1).1; rcases mem_insert.mp hv' with rfl|h; exact (mem_filter.mp ht5).1; exact (mem_filter.mp (hBs3_sub h)).1))
          (fun d hd => by
            rcases mem_insert.mp hd with rfl | hd'
            · exact hp12
            · rcases mem_insert.mp hd' with rfl | hdB
              · exact hp52
              · obtain ⟨u, hu⟩ := (hhit d hdB).2.1
                exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hdB (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
          (fun d hd => by
            rcases mem_insert.mp hd with rfl | hd'
            · exact hp13
            · rcases mem_insert.mp hd' with rfl | hdB
              · exact hp53
              · obtain ⟨u, hu⟩ := (hhit d hdB).2.2.1
                exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_erase.mpr ⟨fun h => hno_w d hdB (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩)
        rw [card_insert_of_notMem (by simp [h15, h4n3 t1 ht1]), card_insert_of_notMem (h4n3 t5 ht5)] at hG_le4; omega
  · have hG_le4 := tri_hit_card_le4 hlin hab hac haz hbc hby hcx hxy
      (mem_filter.mp ht2).1 (mem_filter.mp ht3).1 (mem_filter.mp ht4).1 ht2e ht3e ht4e
      (G := insert t1 (insert t5 Bs3))
      (insert_subset (mem_filter.mp ht1).1 (insert_subset (mem_filter.mp ht5).1 (Subset.trans hBs3_sub (filter_subset _ _))))
      (by simp [h12.symm, h25, h4n3 t2 ht2]) (by simp [h13.symm, h35, h4n3 t3 ht3]) (by simp [h14.symm, h45, h4n3 t4 ht4])
      (fun d hd => by
        rcases mem_insert.mp hd with rfl | hd'
        · exact ⟨hi12, hi13, hi14⟩
        · rcases mem_insert.mp hd' with rfl | hdB
          · exact ⟨hi52, hi53, hi54⟩
          · exact ⟨(hhit d hdB).2.1, (hhit d hdB).2.2.1, (hhit d hdB).2.2.2.1⟩)
    rw [card_insert_of_notMem (by simp [h15, h4n3 t1 ht1]), card_insert_of_notMem (h4n3 t5 ht5)] at hG_le4; omega

/- Case A ¬HasO1: for each x ∈ v0, at most 1 block in mkL4 L containing x hits all 5 of v0..v4! -/
private lemma caseA_noO1 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {Bs4 : Finset Block13} (hBs4_sub : Bs4 ⊆ mkL4 L) (hBs4_c : 4 ≤ Bs4.card)
    {v0 v1 v2 v3 v4 : Block13}
    (hv0 : v0 ∈ mkT3 L) (hv1 : v1 ∈ mkT3 L) (hv2 : v2 ∈ mkT3 L) (hv3 : v3 ∈ mkT3 L) (hv4 : v4 ∈ mkT3 L)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (_h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (_h24 : v2 ≠ v4) (_h34 : v3 ≠ v4)
    (hi01 : (v0 ∩ v1).Nonempty) (hi02 : (v0 ∩ v2).Nonempty) (hi03 : (v0 ∩ v3).Nonempty) (hi04 : (v0 ∩ v4).Nonempty)
    (hi12 : (v1 ∩ v2).Nonempty) (hi14 : (v1 ∩ v4).Nonempty) (hi23 : (v2 ∩ v3).Nonempty)
    (hd34 : Disjoint v3 v4) (hd13 : Disjoint v1 v3) (hd24 : Disjoint v2 v4)
    (hhit : ∀ b ∈ Bs4, (b ∩ v0).Nonempty ∧ (b ∩ v1).Nonempty ∧ (b ∩ v2).Nonempty ∧ (b ∩ v3).Nonempty ∧ (b ∩ v4).Nonempty) :
    False := by
  classical
  let f : Block13 → Fin 13 := fun d => if h : (d ∩ v0).Nonempty then h.choose else 0
  have hf_mem : ∀ d ∈ Bs4, f d ∈ v0 := fun d hd => by
    simp only [f, dif_pos (hhit d hd).1]; exact (mem_inter.mp (hhit d hd).1.choose_spec).2
  have huniq : ∀ d1 ∈ Bs4, ∀ d2 ∈ Bs4, d1 ≠ d2 → ∀ x ∈ v0, x ∈ d1 → x ∈ d2 → False := by
    intro d1 hd1 d2 hd2 hne x hxv0 hxd1 hxd2
    have h4n3 : ∀ d ∈ Bs4, ∀ v ∈ mkT3 L, (d ∩ v).card ≤ 1 := fun d hd v hv =>
      hlin d (mem_filter.mp (hBs4_sub hd)).1 v (mem_filter.mp hv).1
        (fun h => by subst h; have h4 := (mem_filter.mp (hBs4_sub hd)).2; have h3 := (mem_filter.mp hv).2; omega)
    have hmiss2 : ∀ d ∈ Bs4, x ∈ d → ∀ v ∈ mkT3 L, x ∈ v → ∀ y ∈ v, y ≠ x → y ∉ d := fun d hd hxd v hv hxv y hyv hyx hyd => by
      have hsub : ({x, y} : Block13) ⊆ d ∩ v :=
        insert_subset (mem_inter.mpr ⟨hxd, hxv⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyd, hyv⟩))
      have := card_le_card hsub; rw [card_pair hyx.symm] at this; have := h4n3 d hd v hv; omega
    -- Helper: if v ∈ mkT3 L has 2 distinct elements p ≠ q that are BOTH missing from d1 and d2, and both d1, d2 hit v,
    -- then d1 and d2 must share the 3rd element of v (≠ x if x ∉ v), contradicting |d1 ∩ d2| <= 1!
    have hforce : ∀ v ∈ mkT3 L, x ∉ v → (d1 ∩ v).Nonempty → (d2 ∩ v).Nonempty →
        ∀ p q : Fin 13, p ∈ v → q ∈ v → p ≠ q → p ∉ d1 → p ∉ d2 → q ∉ d1 → q ∉ d2 → False := by
      intro v hv hxv hd1v hd2v p q hpv hqv hpq hp1 hp2 hq1 hq2
      obtain ⟨r, hrp, hrq, hveq⟩ := pair_card2_other hpq (mem_filter.mp hv).2 hpv hqv
      have hrx : r ≠ x := fun h => hxv (h ▸ hveq.symm ▸ by simp)
      have hrd1 : r ∈ d1 := by
        obtain ⟨u, hu⟩ := hd1v; obtain ⟨hud, huv⟩ := mem_inter.mp hu
        rw [hveq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl|rfl|rfl; exact absurd hud hp1; exact absurd hud hq1; exact hud
      have hrd2 : r ∈ d2 := by
        obtain ⟨u, hu⟩ := hd2v; obtain ⟨hud, huv⟩ := mem_inter.mp hu
        rw [hveq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl|rfl|rfl; exact absurd hud hp2; exact absurd hud hq2; exact hud
      have hsub : ({x, r} : Block13) ⊆ d1 ∩ d2 :=
        insert_subset (mem_inter.mpr ⟨hxd1, hxd2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hrd1, hrd2⟩))
      have := card_le_card hsub; rw [card_pair hrx.symm] at this
      have := hlin d1 (mem_filter.mp (hBs4_sub hd1)).1 d2 (mem_filter.mp (hBs4_sub hd2)).1 hne; omega
    have huniq_v : ∀ va vb : Block13, va ∈ mkT3 L → vb ∈ mkT3 L → va ≠ vb →
        ∀ u w : Fin 13, u ∈ va → u ∈ vb → w ∈ va → w ∈ vb → u = w := fun va vb hva hvb hab u w hu1 hu2 hw1 hw2 => by
      by_contra hne'
      have hsub : ({u, w} : Block13) ⊆ va ∩ vb :=
        insert_subset (mem_inter.mpr ⟨hu1, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1, hw2⟩))
      have := card_le_card hsub; rw [card_pair hne'] at this
      have := hlin va (mem_filter.mp hva).1 vb (mem_filter.mp hvb).1 hab; omega
    obtain ⟨p01, hp01⟩ := hi01; obtain ⟨p01_0, p01_1⟩ := mem_inter.mp hp01
    obtain ⟨p02, hp02⟩ := hi02; obtain ⟨p02_0, p02_2⟩ := mem_inter.mp hp02
    obtain ⟨p03, hp03⟩ := hi03; obtain ⟨p03_0, p03_3⟩ := mem_inter.mp hp03
    obtain ⟨p04, hp04⟩ := hi04; obtain ⟨p04_0, p04_4⟩ := mem_inter.mp hp04
    obtain ⟨q12, hq12⟩ := hi12; obtain ⟨q12_1, q12_2⟩ := mem_inter.mp hq12
    obtain ⟨q14, hq14⟩ := hi14; obtain ⟨q14_1, q14_4⟩ := mem_inter.mp hq14
    obtain ⟨q23, hq23⟩ := hi23; obtain ⟨q23_2, q23_3⟩ := mem_inter.mp hq23
    by_cases hx1 : x ∈ v1
    · by_cases hx2 : x ∈ v2
      · -- Case 1: x ∈ v1 ∧ x ∈ v2 -> v3 misses p03 and q23!
        have hxv3 : x ∉ v3 := Finset.disjoint_left.mp hd13 hx1
        have hp03x : p03 ≠ x := fun h => hxv3 (h ▸ p03_3)
        have hq23x : q23 ≠ x := fun h => hxv3 (h ▸ q23_3)
        have hpq : p03 ≠ q23 := fun h => hp03x (huniq_v v0 v2 hv0 hv2 h02 p03 x p03_0 (h ▸ q23_2) hxv0 hx2)
        exact hforce v3 hv3 hxv3 (hhit d1 hd1).2.2.2.1 (hhit d2 hd2).2.2.2.1 p03 q23 p03_3 q23_3 hpq
          (hmiss2 d1 hd1 hxd1 v0 hv0 hxv0 p03 p03_0 hp03x) (hmiss2 d2 hd2 hxd2 v0 hv0 hxv0 p03 p03_0 hp03x)
          (hmiss2 d1 hd1 hxd1 v2 hv2 hx2 q23 q23_2 hq23x) (hmiss2 d2 hd2 hxd2 v2 hv2 hx2 q23 q23_2 hq23x)
      · -- Case 2: x ∈ v1 ∧ x ∉ v2 -> v2 misses p02 and q12!
        have hp02x : p02 ≠ x := fun h => hx2 (h ▸ p02_2)
        have hq12x : q12 ≠ x := fun h => hx2 (h ▸ q12_2)
        have hpq : p02 ≠ q12 := fun h => hp02x (huniq_v v0 v1 hv0 hv1 h01 p02 x p02_0 (h ▸ q12_1) hxv0 hx1)
        exact hforce v2 hv2 hx2 (hhit d1 hd1).2.2.1 (hhit d2 hd2).2.2.1 p02 q12 p02_2 q12_2 hpq
          (hmiss2 d1 hd1 hxd1 v0 hv0 hxv0 p02 p02_0 hp02x) (hmiss2 d2 hd2 hxd2 v0 hv0 hxv0 p02 p02_0 hp02x)
          (hmiss2 d1 hd1 hxd1 v1 hv1 hx1 q12 q12_1 hq12x) (hmiss2 d2 hd2 hxd2 v1 hv1 hx1 q12 q12_1 hq12x)
    · by_cases hx2 : x ∈ v2
      · -- Case 3: x ∉ v1 ∧ x ∈ v2 -> v1 misses p01 and q12!
        have hp01x : p01 ≠ x := fun h => hx1 (h ▸ p01_1)
        have hq12x : q12 ≠ x := fun h => hx1 (h ▸ q12_1)
        have hpq : p01 ≠ q12 := fun h => hp01x (huniq_v v0 v2 hv0 hv2 h02 p01 x p01_0 (h ▸ q12_2) hxv0 hx2)
        exact hforce v1 hv1 hx1 (hhit d1 hd1).2.1 (hhit d2 hd2).2.1 p01 q12 p01_1 q12_1 hpq
          (hmiss2 d1 hd1 hxd1 v0 hv0 hxv0 p01 p01_0 hp01x) (hmiss2 d2 hd2 hxd2 v0 hv0 hxv0 p01 p01_0 hp01x)
          (hmiss2 d1 hd1 hxd1 v2 hv2 hx2 q12 q12_2 hq12x) (hmiss2 d2 hd2 hxd2 v2 hv2 hx2 q12 q12_2 hq12x)
      · -- Case 4: x ∉ v1 ∧ x ∉ v2
        by_cases hx3 : x ∈ v3
        · -- v2 misses p02 and q23!
          have hp02x : p02 ≠ x := fun h => hx2 (h ▸ p02_2)
          have hq23x : q23 ≠ x := fun h => hx2 (h ▸ q23_2)
          have hpq : p02 ≠ q23 := fun h => hp02x (huniq_v v0 v3 hv0 hv3 h03 p02 x p02_0 (h ▸ q23_3) hxv0 hx3)
          exact hforce v2 hv2 hx2 (hhit d1 hd1).2.2.1 (hhit d2 hd2).2.2.1 p02 q23 p02_2 q23_2 hpq
            (hmiss2 d1 hd1 hxd1 v0 hv0 hxv0 p02 p02_0 hp02x) (hmiss2 d2 hd2 hxd2 v0 hv0 hxv0 p02 p02_0 hp02x)
            (hmiss2 d1 hd1 hxd1 v3 hv3 hx3 q23 q23_3 hq23x) (hmiss2 d2 hd2 hxd2 v3 hv3 hx3 q23 q23_3 hq23x)
        · by_cases hx4 : x ∈ v4
          · -- v1 misses p01 and q14!
            have hp01x : p01 ≠ x := fun h => hx1 (h ▸ p01_1)
            have hq14x : q14 ≠ x := fun h => hx1 (h ▸ q14_1)
            have hpq : p01 ≠ q14 := fun h => hp01x (huniq_v v0 v4 hv0 hv4 h04 p01 x p01_0 (h ▸ q14_4) hxv0 hx4)
            exact hforce v1 hv1 hx1 (hhit d1 hd1).2.1 (hhit d2 hd2).2.1 p01 q14 p01_1 q14_1 hpq
              (hmiss2 d1 hd1 hxd1 v0 hv0 hxv0 p01 p01_0 hp01x) (hmiss2 d2 hd2 hxd2 v0 hv0 hxv0 p01 p01_0 hp01x)
              (hmiss2 d1 hd1 hxd1 v4 hv4 hx4 q14 q14_4 hq14x) (hmiss2 d2 hd2 hxd2 v4 hv4 hx4 q14 q14_4 hq14x)
          · -- x ∉ v1, v2, v3, v4! So p01, p02, p03, p04 ∈ v0 \ {x} (card 2)!
            have hp01x : p01 ≠ x := fun h => hx1 (h ▸ p01_1)
            have hp02x : p02 ≠ x := fun h => hx2 (h ▸ p02_2)
            have hp03x : p03 ≠ x := fun h => hx3 (h ▸ p03_3)
            have hp04x : p04 ≠ x := fun h => hx4 (h ▸ p04_4)
            have h34_ne : p03 ≠ p04 := fun h => Finset.disjoint_left.mp hd34 p03_3 (h ▸ p04_4)
            have hv0_eq : v0 = {x, p03, p04} := (eq_of_subset_of_card_le
              (insert_subset hxv0 (insert_subset p03_0 (singleton_subset_iff.mpr p04_0)))
              (by rw [card_insert_of_notMem (by simp [hp03x.symm, hp04x.symm]), card_pair h34_ne, (mem_filter.mp hv0).2])).symm
            -- p01 ∈ {p03, p04} and Disjoint v1 v3 -> p01 = p04! Similarly p02 = p03!
            have hp01_eq : p01 = p04 := by
              have h := hv0_eq ▸ p01_0; simp only [mem_insert, mem_singleton] at h
              rcases h with rfl|rfl|rfl
              · exact absurd rfl hp01x
              · exact absurd p03_3 (Finset.disjoint_left.mp hd13 p01_1)
              · rfl
            have hp02_eq : p02 = p03 := by
              have h := hv0_eq ▸ p02_0; simp only [mem_insert, mem_singleton] at h
              rcases h with rfl|rfl|rfl
              · exact absurd rfl hp02x
              · rfl
              · exact absurd p04_4 (Finset.disjoint_left.mp hd24 p02_2)
            -- Now d \ {x} (card 3) hits v3.erase p03, v4.erase p04, v1.erase p04, v2.erase p03!
            -- And v3.erase p03, v4.erase p04, (v1.erase p04 ∪ v2.erase p03) are PAIRWISE DISJOINT!
            -- So d must hit v1.erase p04 and v2.erase p03 in the SAME vertex -> q12!
            have hq12x : q12 ≠ x := fun h => hx1 (h ▸ q12_1)
            have hmust_q12 : ∀ d ∈ Bs4, x ∈ d → q12 ∈ d := by
              intro d hd hxd
              obtain ⟨z3, hz3⟩ := (hhit d hd).2.2.2.1; obtain ⟨hz3d, hz3v⟩ := mem_inter.mp hz3
              obtain ⟨z4, hz4⟩ := (hhit d hd).2.2.2.2; obtain ⟨hz4d, hz4v⟩ := mem_inter.mp hz4
              obtain ⟨z1, hz1⟩ := (hhit d hd).2.1; obtain ⟨hz1d, hz1v⟩ := mem_inter.mp hz1
              obtain ⟨z2, hz2⟩ := (hhit d hd).2.2.1; obtain ⟨hz2d, hz2v⟩ := mem_inter.mp hz2
              have hz3_ne : z3 ≠ p03 := fun h => hmiss2 d hd hxd v0 hv0 hxv0 p03 p03_0 hp03x (h ▸ hz3d)
              have hz4_ne : z4 ≠ p04 := fun h => hmiss2 d hd hxd v0 hv0 hxv0 p04 p04_0 hp04x (h ▸ hz4d)
              have hz1_ne : z1 ≠ p04 := fun h => hmiss2 d hd hxd v0 hv0 hxv0 p04 p04_0 hp04x (h ▸ hz1d)
              have hz2_ne : z2 ≠ p03 := fun h => hmiss2 d hd hxd v0 hv0 hxv0 p03 p03_0 hp03x (h ▸ hz2d)
              have hz3x : z3 ≠ x := fun h => hx3 (h ▸ hz3v)
              have hz4x : z4 ≠ x := fun h => hx4 (h ▸ hz4v)
              have hz1x : z1 ≠ x := fun h => hx1 (h ▸ hz1v)
              have hz2x : z2 ≠ x := fun h => hx2 (h ▸ hz2v)
              have hz34 : z3 ≠ z4 := fun h => Finset.disjoint_left.mp hd34 hz3v (h ▸ hz4v)
              have hz31 : z3 ≠ z1 := fun h => Finset.disjoint_left.mp hd13 hz1v (h ▸ hz3v)
              have hz42 : z4 ≠ z2 := fun h => Finset.disjoint_left.mp hd24 hz2v (h ▸ hz4v)
              have hz32 : z3 ≠ z2 := fun h => hz3_ne (huniq_v v2 v3 hv2 hv3 h23 z3 p03 (h ▸ hz2v) hz3v (hp02_eq ▸ p02_2) p03_3)
              have hz41 : z4 ≠ z1 := fun h => hz4_ne (huniq_v v1 v4 hv1 hv4 h14 z4 p04 (h ▸ hz1v) hz4v (hp01_eq ▸ p01_1) p04_4)
              have hz12 : z1 = z2 := by
                by_contra hne12
                have hsub : ({x, z3, z4, z1, z2} : Block13) ⊆ d :=
                  insert_subset hxd (insert_subset hz3d (insert_subset hz4d (insert_subset hz1d (singleton_subset_iff.mpr hz2d))))
                have hc5 : ({x, z3, z4, z1, z2} : Block13).card = 5 := by
                  rw [card_insert_of_notMem (by simp [hz3x.symm, hz4x.symm, hz1x.symm, hz2x.symm]),
                      card_insert_of_notMem (by simp [hz34, hz31, hz32]),
                      card_insert_of_notMem (by simp [hz41, hz42]), card_pair hne12]
                have := card_le_card hsub; have hd4 := (mem_filter.mp (hBs4_sub hd)).2; omega
              have hq_eq : z1 = q12 := huniq_v v1 v2 hv1 hv2 h12 z1 q12 hz1v (hz12 ▸ hz2v) q12_1 q12_2
              exact hq_eq ▸ hz1d
            have hsub : ({x, q12} : Block13) ⊆ d1 ∩ d2 :=
              insert_subset (mem_inter.mpr ⟨hxd1, hxd2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hmust_q12 d1 hd1 hxd1, hmust_q12 d2 hd2 hxd2⟩))
            have := card_le_card hsub; rw [card_pair hq12x.symm] at this
            have := hlin d1 (mem_filter.mp (hBs4_sub hd1)).1 d2 (mem_filter.mp (hBs4_sub hd2)).1 hne; omega
  have hf_inj : Set.InjOn f ↑Bs4 := fun d1 hd1 d2 hd2 heq => by
    by_contra hne
    have h1 := (hhit d1 hd1).1.choose_spec; have h2 := (hhit d2 hd2).1.choose_spec
    have he : (hhit d1 hd1).1.choose = (hhit d2 hd2).1.choose := by
      simp only [f, dif_pos (hhit d1 hd1).1, dif_pos (hhit d2 hd2).1] at heq; exact heq
    exact huniq d1 hd1 d2 hd2 hne (hhit d1 hd1).1.choose (mem_inter.mp h1).2 (mem_inter.mp h1).1 (he ▸ (mem_inter.mp h2).1)
  have hle3 := card_le_card (Finset.image_subset_iff.mpr hf_mem)
  rw [card_image_of_injOn hf_inj, (mem_filter.mp hv0).2] at hle3; omega

/- 10-vertex compatibility check for tight C5: unique 5-clique is {5, 6, 7, 8, 9} (the 5 Type-2 patterns)! -/
private def c5Pat (p : Fin 10) : Finset (Fin 10) :=
  if p.1 < 5 then
    let i := p.1
    {⟨i, by omega⟩, ⟨5 + (i + 2) % 5, by omega⟩, ⟨5 + (i + 3) % 5, by omega⟩, ⟨5 + (i + 4) % 5, by omega⟩}
  else
    let i := p.1 - 5
    {⟨i, by omega⟩, ⟨(i + 2) % 5, by omega⟩, ⟨5 + (i + 4) % 5, by omega⟩}

private def c5PatMem (p k : Fin 10) : Bool :=
  if p.1 < 5 then
    let i := p.1
    k.1 == i || k.1 == 5 + (i + 2) % 5 || k.1 == 5 + (i + 3) % 5 || k.1 == 5 + (i + 4) % 5
  else
    let i := p.1 - 5
    k.1 == i || k.1 == (i + 2) % 5 || k.1 == 5 + (i + 4) % 5

private def c5Compat (p q : Fin 10) : Bool :=
  ((List.finRange 10).countP fun k => c5PatMem p k && c5PatMem q k) ≤ 1

private lemma c5Pat_iff (p k : Fin 10) : k ∈ c5Pat p ↔ c5PatMem p k = true := by
  revert p k; decide

private lemma c5Compat_iff (p q : Fin 10) : c5Compat p q = true ↔ (c5Pat p ∩ c5Pat q).card ≤ 1 := by
  revert p q; decide

private lemma c5_unique_5clique_check :
    (List.finRange 10).all (fun p0 =>
    (List.finRange 10).all (fun p1 => !decide (p0.1 < p1.1) || !c5Compat p0 p1 ||
    (List.finRange 10).all (fun p2 => !decide (p1.1 < p2.1) || !c5Compat p0 p2 || !c5Compat p1 p2 ||
    (List.finRange 10).all (fun p3 => !decide (p2.1 < p3.1) || !c5Compat p0 p3 || !c5Compat p1 p3 || !c5Compat p2 p3 ||
    (List.finRange 10).all (fun p4 => !decide (p3.1 < p4.1) || !c5Compat p0 p4 || !c5Compat p1 p4 || !c5Compat p2 p4 || !c5Compat p3 p4 ||
      (p0.1 == 5 && p1.1 == 6 && p2.1 == 7 && p3.1 == 8 && p4.1 == 9)))))) = true := by decide

private lemma c5_unique_5clique :
    ∀ p0 p1 p2 p3 p4 : Fin 10,
      p0 < p1 → p1 < p2 → p2 < p3 → p3 < p4 →
      c5Compat p0 p1 = true → c5Compat p0 p2 = true → c5Compat p0 p3 = true → c5Compat p0 p4 = true →
      c5Compat p1 p2 = true → c5Compat p1 p3 = true → c5Compat p1 p4 = true →
      c5Compat p2 p3 = true → c5Compat p2 p4 = true → c5Compat p3 p4 = true →
      p0 = 5 ∧ p1 = 6 ∧ p2 = 7 ∧ p3 = 8 ∧ p4 = 9 := by
  intro p0 p1 p2 p3 p4 h01 h12 h23 h34 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34
  have h := c5_unique_5clique_check
  simp only [Fin.lt_def] at h01 h12 h23 h34
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h p0 p1
  simp only [h01, c01, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, true_implies] at h1
  have h2 := h1 p2
  simp only [h12, c02, c12, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, true_implies] at h2
  have h3 := h2 p3
  simp only [h23, c03, c13, c23, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, true_implies] at h3
  have h4 := h3 p4
  simp only [h34, c04, c14, c24, c34, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h4
  exact ⟨Fin.ext h4.1.1.1.1, Fin.ext h4.1.1.1.2, Fin.ext h4.1.1.2, Fin.ext h4.1.2, Fin.ext h4.2⟩

private lemma c5Pat_card_ge3 : ∀ p : Fin 10, 3 ≤ (c5Pat p).card := by decide
private lemma c5Pat_t2_card3 : ∀ j : Fin 5, (c5Pat ⟨5 + j.1, by omega⟩).card = 3 := by decide
private lemma c5Pat_t2_disj : ∀ j : Fin 5, Disjoint (c5Pat ⟨5 + j.1, by omega⟩) (c5Pat ⟨5 + (j + 1).1, by omega⟩) := by decide
private lemma c5Pat_t2_mem : ∀ ii : Fin 5,
    (⟨ii.1, by omega⟩ : Fin 10) ∈ c5Pat ⟨5 + ii.1, by omega⟩ ∧
    (⟨(ii.1 + 2) % 5, by omega⟩ : Fin 10) ∈ c5Pat ⟨5 + ii.1, by omega⟩ ∧
    (⟨5 + (ii.1 + 4) % 5, by omega⟩ : Fin 10) ∈ c5Pat ⟨5 + ii.1, by omega⟩ := by decide
private lemma fin5_arith (i : Fin 5) :
    ((i - 1) + 2 = i + 1) ∧ ((i + 2) - 1 = i + 1) ∧ ((i + 3) - 1 = i + 2) ∧
    ((i + 4) - 1 = i + 3) ∧ (i + 4 = i - 1) ∧ ((i + 3) + 2 = i) ∧
    ((i + 3) + 4 = i + 2) ∧ (((i + 3) + 4) - 1 = i + 1) := by revert i; decide
private lemma fin5_nonadj : ∀ a b : Fin 5, a ≠ b → b ≠ a + 1 → a ≠ b + 1 → b = a + 2 ∨ a = b + 2 := by decide
private lemma c5Pat_2_in_57 : (2 : Fin 10) ∈ c5Pat 5 ∧ (2 : Fin 10) ∈ c5Pat 7 := by decide

/- If a tight C5 exists in T3 (all 5 blocks of Bs hit all 5 of t0..t4), then 2 blocks of Bs are DISJOINT! -/
private lemma caseA_C5_exists_disj {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {Bs : Finset Block13} (hBs_sub : Bs ⊆ mkL4 L) (hBs_c : Bs.card = 5)
    {t : Fin 5 → Block13}
    (ht : ∀ i, t i ∈ mkT3 L)
    (ht_inj : Function.Injective t)
    (hi_adj : ∀ i : Fin 5, (t i ∩ t (i + 1)).Nonempty)
    (hd_non : ∀ i : Fin 5, Disjoint (t i) (t (i + 2)))
    (hhit : ∀ b ∈ Bs, ∀ i : Fin 5, (b ∩ t i).Nonempty) :
    ∃ b1 ∈ Bs, ∃ b2 ∈ Bs, b1 ≠ b2 ∧ Disjoint b1 b2 := by
  classical
  -- Extract v i ∈ t i ∩ t (i+1) and w i = unique 3rd element of t i
  have hv_ex : ∀ i : Fin 5, ∃ u : Fin 13, u ∈ t i ∧ u ∈ t (i + 1) := fun i =>
    let ⟨u, hu⟩ := hi_adj i; ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
  let v : Fin 5 → Fin 13 := fun i => (hv_ex i).choose
  have hv1 : ∀ i : Fin 5, v i ∈ t i := fun i => (hv_ex i).choose_spec.1
  have hv2 : ∀ i : Fin 5, v i ∈ t (i + 1) := fun i => (hv_ex i).choose_spec.2
  have hv_ne_adj : ∀ i : Fin 5, v (i - 1) ≠ v i := fun i h => by
    have h1 : v i ∈ t (i - 1) := h ▸ hv1 (i - 1)
    have h2 : v i ∈ t (i + 1) := hv2 i
    exact Finset.disjoint_left.mp ((fin5_arith i).1 ▸ hd_non (i - 1)) h1 h2
  have hw_ex : ∀ i : Fin 5, ∃ u : Fin 13, u ≠ v (i - 1) ∧ u ≠ v i ∧ t i = {v (i - 1), v i, u} := fun i => by
    have h1 : v (i - 1) ∈ t i := by have := hv2 (i - 1); rwa [sub_add_cancel] at this
    exact pair_card2_other (hv_ne_adj i) (mem_filter.mp (ht i)).2 h1 (hv1 i)
  let w : Fin 5 → Fin 13 := fun i => (hw_ex i).choose
  have hteq : ∀ i : Fin 5, t i = {v (i - 1), v i, w i} := fun i => (hw_ex i).choose_spec.2.2
  let emb : Fin 10 → Fin 13 := fun k =>
    if h : k.1 < 5 then v ⟨k.1, h⟩ else w ⟨k.1 - 5, by omega⟩
  have hv_in_ti : ∀ i : Fin 5, v (i - 1) ∈ t i := fun i => by rw [hteq i]; simp
  have hw_in_ti : ∀ i : Fin 5, w i ∈ t i := fun i => by rw [hteq i]; simp
  have hd_non' : ∀ i j : Fin 5, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → Disjoint (t i) (t j) := fun i j h1 h2 h3 => by
    rcases fin5_nonadj i j h1 h2 h3 with rfl | rfl
    · exact hd_non i
    · exact (hd_non j).symm
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    by_contra hne
    have hvv : ∀ i j : Fin 5, i ≠ j → v i ≠ v j := fun i j hij h => by
      by_cases h1 : j = i + 1
      · subst h1; have := hv_ne_adj (i + 1); rw [add_sub_cancel_right] at this; exact this h
      · by_cases h2 : i = j + 1
        · subst h2; have := hv_ne_adj (j + 1); rw [add_sub_cancel_right] at this; exact this h.symm
        · exact Finset.disjoint_left.mp (hd_non' i j hij h1 h2) (hv1 i) (h ▸ hv1 j)
    have hvw : ∀ i j : Fin 5, v i ≠ w j := fun i j h => by
      have hw_only : ∀ k : Fin 5, k ≠ j → w j ∉ t k := fun k hkj hwk => by
        by_cases hadj : k = j + 1 ∨ j = k + 1
        · rcases hadj with rfl | rfl
          · have hsub : ({v j, w j} : Block13) ⊆ t j ∩ t (j + 1) :=
              insert_subset (mem_inter.mpr ⟨hv1 j, hv2 j⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw_in_ti j, hwk⟩))
            have := card_le_card hsub; rw [card_pair (hw_ex j).choose_spec.2.1.symm] at this
            have := hlin (t j) (mem_filter.mp (ht j)).1 (t (j + 1)) (mem_filter.mp (ht (j + 1))).1 (fun he => by have := ht_inj he; fin_cases j <;> simp at this); omega
          · have hsub : ({v k, w (k + 1)} : Block13) ⊆ t (k + 1) ∩ t k :=
              insert_subset (mem_inter.mpr ⟨hv2 k, hv1 k⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw_in_ti (k + 1), hwk⟩))
            have hne' : v k ≠ w (k + 1) := by
              have h0 : w (k + 1) ≠ v ((k + 1) - 1) := (hw_ex (k + 1)).choose_spec.1
              rw [add_sub_cancel_right] at h0; exact h0.symm
            have := card_le_card hsub; rw [card_pair hne'] at this
            have := hlin (t (k + 1)) (mem_filter.mp (ht (k + 1))).1 (t k) (mem_filter.mp (ht k)).1 (fun he => by have := ht_inj he; fin_cases k <;> simp at this); omega
        · push Not at hadj
          exact Finset.disjoint_left.mp (hd_non' j k hkj.symm hadj.1 hadj.2) (hw_in_ti j) hwk
      by_cases hij : i = j
      · subst hij; exact (hw_ex i).choose_spec.2.1 h.symm
      · exact hw_only i hij (h ▸ hv1 i)
    have hww : ∀ i j : Fin 5, i ≠ j → w i ≠ w j := fun i j hij h => by
      have hw_only : ∀ k : Fin 5, k ≠ j → w j ∉ t k := fun k hkj hwk => by
        by_cases hadj : k = j + 1 ∨ j = k + 1
        · rcases hadj with rfl | rfl
          · have hsub : ({v j, w j} : Block13) ⊆ t j ∩ t (j + 1) :=
              insert_subset (mem_inter.mpr ⟨hv1 j, hv2 j⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw_in_ti j, hwk⟩))
            have := card_le_card hsub; rw [card_pair (hw_ex j).choose_spec.2.1.symm] at this
            have := hlin (t j) (mem_filter.mp (ht j)).1 (t (j + 1)) (mem_filter.mp (ht (j + 1))).1 (fun he => by have := ht_inj he; fin_cases j <;> simp at this); omega
          · have hsub : ({v k, w (k + 1)} : Block13) ⊆ t (k + 1) ∩ t k :=
              insert_subset (mem_inter.mpr ⟨hv2 k, hv1 k⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw_in_ti (k + 1), hwk⟩))
            have hne' : v k ≠ w (k + 1) := by
              have h0 : w (k + 1) ≠ v ((k + 1) - 1) := (hw_ex (k + 1)).choose_spec.1
              rw [add_sub_cancel_right] at h0; exact h0.symm
            have := card_le_card hsub; rw [card_pair hne'] at this
            have := hlin (t (k + 1)) (mem_filter.mp (ht (k + 1))).1 (t k) (mem_filter.mp (ht k)).1 (fun he => by have := ht_inj he; fin_cases k <;> simp at this); omega
        · push Not at hadj
          exact Finset.disjoint_left.mp (hd_non' j k hkj.symm hadj.1 hadj.2) (hw_in_ti j) hwk
      exact hw_only i hij (h ▸ hw_in_ti i)
    simp only [emb] at hab
    split_ifs at hab with ha hb
    · exact hvv _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hab
    · exact hvw _ _ hab
    · exact hvw _ _ hab.symm
    · exact hww _ _ (fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))) hab
  -- For every b ∈ Bs, ∃ p : Fin 10 such that (c5Pat p).image emb ⊆ b!
  have hpat : ∀ b ∈ Bs, ∃ p : Fin 10, (c5Pat p).image emb ⊆ b := by
    intro b hb
    have hb_le1 : ∀ i : Fin 5, (b ∩ t i).card ≤ 1 := fun i =>
      hlin b (mem_filter.mp (hBs_sub hb)).1 (t i) (mem_filter.mp (ht i)).1
        (fun h => by subst h; have h4 := (mem_filter.mp (hBs_sub hb)).2; have h3 := (mem_filter.mp (ht i)).2; omega)
    have hno_adj_v : ∀ i : Fin 5, ¬ (v (i - 1) ∈ b ∧ v i ∈ b) := fun i ⟨h1, h2⟩ => by
      have hsub : ({v (i - 1), v i} : Block13) ⊆ b ∩ t i :=
        insert_subset (mem_inter.mpr ⟨h1, hv_in_ti i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hv1 i⟩))
      have := card_le_card hsub; rw [card_pair (hv_ne_adj i)] at this; have := hb_le1 i; omega
    have hw_if_miss : ∀ i : Fin 5, v (i - 1) ∉ b → v i ∉ b → w i ∈ b := fun i h1 h2 => by
      obtain ⟨u, hu⟩ := hhit b hb i; obtain ⟨hub, hut⟩ := mem_inter.mp hu
      rw [hteq i] at hut; simp only [mem_insert, mem_singleton] at hut
      rcases hut with rfl|rfl|rfl; exact absurd hub h1; exact absurd hub h2; exact hub
    let Vb := (Finset.univ : Finset (Fin 5)).filter fun i => v i ∈ b
    have hVb_ne0 : Vb.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      have hv_out : ∀ i : Fin 5, v i ∉ b := fun i h => notMem_empty i (h0 ▸ mem_filter.mpr ⟨mem_univ i, h⟩)
      have h5 : (Finset.univ.image w) ⊆ b := fun u hu => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu; exact hw_if_miss i (hv_out (i - 1)) (hv_out i)
      have hw_inj : Function.Injective w := fun i j h => by
        have h' : emb ⟨5 + i.1, by omega⟩ = emb ⟨5 + j.1, by omega⟩ := by
          simp only [emb]; split_ifs <;> try omega
          have hi : (⟨5 + i.1 - 5, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp only; omega)
          have hj : (⟨5 + j.1 - 5, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp only; omega)
          rwa [hi, hj]
        have hv := congrArg Fin.val (hemb_inj h'); dsimp only at hv; exact Fin.ext (by omega)
      have := card_le_card h5; rw [card_image_of_injective _ hw_inj, card_univ, Fintype.card_fin] at this
      have hb4 := (mem_filter.mp (hBs_sub hb)).2; omega
    obtain ⟨i, hi⟩ := hVb_ne0
    have hvi : v i ∈ b := (mem_filter.mp hi).2
    have hvi1 : v (i + 1) ∉ b := fun h => hno_adj_v (i + 1) ⟨by rwa [add_sub_cancel_right], h⟩
    have hvi4 : v (i - 1) ∉ b := fun h => hno_adj_v i ⟨h, hvi⟩
    by_cases hvi2 : v (i + 2) ∈ b
    · refine ⟨⟨5 + i.1, by omega⟩, ?_⟩
      have hvi3 : v (i + 3) ∉ b := fun h => hno_adj_v (i + 3) ⟨(fin5_arith i).2.2.1.symm ▸ hvi2, h⟩
      have hwi4 : w (i + 4) ∈ b := hw_if_miss (i + 4) ((fin5_arith i).2.2.2.1.symm ▸ hvi3) ((fin5_arith i).2.2.2.2.1.symm ▸ hvi4)
      intro u hu; obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
      simp only [c5Pat, show ¬ (5 + i.1 < 5) by omega, ↓reduceIte, Nat.add_sub_cancel_left, mem_insert, mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · simp only [emb, show i.1 < 5 by omega, ↓reduceDIte]; exact hvi
      · simp only [emb, show (i.1 + 2) % 5 < 5 by omega, ↓reduceDIte]
        have heq : (⟨(i.1 + 2) % 5, by omega⟩ : Fin 5) = i + 2 := Fin.ext (by simp [Fin.val_add])
        rwa [heq]
      · simp only [emb, show ¬ (5 + (i.1 + 4) % 5 < 5) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        have heq : (⟨(i.1 + 4) % 5, by omega⟩ : Fin 5) = i + 4 := Fin.ext (by simp [Fin.val_add])
        rwa [heq]
    · by_cases hvi3 : v (i + 3) ∈ b
      · let j := i + 3
        have hj2 : j + 2 = i := (fin5_arith i).2.2.2.2.2.1
        have hj4 : j + 4 = i + 2 := (fin5_arith i).2.2.2.2.2.2.1
        have hwi2 : w (j + 4) ∈ b := hw_if_miss (j + 4) ((fin5_arith i).2.2.2.2.2.2.2.symm ▸ hvi1) (hj4.symm ▸ hvi2)
        refine ⟨⟨5 + j.1, by omega⟩, ?_⟩
        intro u hu; obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
        simp only [c5Pat, show ¬ (5 + j.1 < 5) by omega, ↓reduceIte, Nat.add_sub_cancel_left, mem_insert, mem_singleton] at hk
        rcases hk with rfl|rfl|rfl
        · simp only [emb, show j.1 < 5 by omega, ↓reduceDIte]; exact hvi3
        · simp only [emb, show (j.1 + 2) % 5 < 5 by omega, ↓reduceDIte]
          have heq : (⟨(j.1 + 2) % 5, by omega⟩ : Fin 5) = i :=
            (Fin.ext (by simp [Fin.val_add]) : (⟨(j.1 + 2) % 5, by omega⟩ : Fin 5) = j + 2).trans hj2
          rwa [heq]
        · simp only [emb, show ¬ (5 + (j.1 + 4) % 5 < 5) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have heq : (⟨(j.1 + 4) % 5, by omega⟩ : Fin 5) = j + 4 := Fin.ext (by simp [Fin.val_add])
          rwa [heq]
      · have hw2' : w (i + 2) ∈ b := hw_if_miss (i + 2) ((fin5_arith i).2.1.symm ▸ hvi1) hvi2
        have hw3' : w (i + 3) ∈ b := hw_if_miss (i + 3) ((fin5_arith i).2.2.1.symm ▸ hvi2) hvi3
        have hw4' : w (i + 4) ∈ b := hw_if_miss (i + 4) ((fin5_arith i).2.2.2.1.symm ▸ hvi3) ((fin5_arith i).2.2.2.2.1.symm ▸ hvi4)
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        intro u hu; obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
        simp only [c5Pat, show i.1 < 5 by omega, ↓reduceIte, mem_insert, mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl
        · simp only [emb, show i.1 < 5 by omega, ↓reduceDIte]; exact hvi
        · simp only [emb, show ¬ (5 + (i.1 + 2) % 5 < 5) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have heq : (⟨(i.1 + 2) % 5, by omega⟩ : Fin 5) = i + 2 := Fin.ext (by simp [Fin.val_add])
          rwa [heq]
        · simp only [emb, show ¬ (5 + (i.1 + 3) % 5 < 5) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have heq : (⟨(i.1 + 3) % 5, by omega⟩ : Fin 5) = i + 3 := Fin.ext (by simp [Fin.val_add])
          rwa [heq]
        · simp only [emb, show ¬ (5 + (i.1 + 4) % 5 < 5) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have heq : (⟨(i.1 + 4) % 5, by omega⟩ : Fin 5) = i + 4 := Fin.ext (by simp [Fin.val_add])
          rwa [heq]
  let patOf : Block13 → Fin 10 := fun b => if h : b ∈ Bs then (hpat b h).choose else 0
  have hpat_sub : ∀ b ∈ Bs, (c5Pat (patOf b)).image emb ⊆ b := fun b hb => by
    simp only [patOf, dif_pos hb]; exact (hpat b hb).choose_spec
  have hpat_compat : ∀ b1 ∈ Bs, ∀ b2 ∈ Bs, b1 ≠ b2 → c5Compat (patOf b1) (patOf b2) = true := by
    intro b1 hb1 b2 hb2 hne
    have hsub : (c5Pat (patOf b1) ∩ c5Pat (patOf b2)).image emb ⊆ b1 ∩ b2 := fun u hu => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hu; obtain ⟨hk1, hk2⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨hpat_sub b1 hb1 (mem_image_of_mem emb hk1), hpat_sub b2 hb2 (mem_image_of_mem emb hk2)⟩
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hemb_inj] at hle
    have h1 := hlin b1 (mem_filter.mp (hBs_sub hb1)).1 b2 (mem_filter.mp (hBs_sub hb2)).1 hne
    exact (c5Compat_iff _ _).mpr (by omega)
  have hpat_inj : Set.InjOn patOf ↑Bs := fun b1 hb1 b2 hb2 heq => by
    by_contra hne
    have hc := (c5Compat_iff _ _).mp (hpat_compat b1 hb1 b2 hb2 hne)
    rw [heq, inter_self] at hc
    have := c5Pat_card_ge3 (patOf b2); omega
  let Ps := Bs.image patOf
  have hPs5 : Ps.card = 5 := by rw [card_image_of_injOn hpat_inj, hBs_c]
  have hPs_cl : ∀ p ∈ Ps, ∀ q ∈ Ps, p ≠ q → c5Compat p q = true := by
    intro p hp q hq hpq
    obtain ⟨b1, hb1, rfl⟩ := mem_image.mp hp; obtain ⟨b2, hb2, rfl⟩ := mem_image.mp hq
    exact hpat_compat b1 hb1 b2 hb2 (fun h => hpq (congrArg patOf h))
  have hPs_eq : Ps = {5, 6, 7, 8, 9} := by
    have hex5 : ∃ p0 p1 p2 p3 p4 : Fin 10, p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ Ps = {p0, p1, p2, p3, p4} := by
      have hne0 : Ps.Nonempty := Finset.card_pos.mp (by omega)
      let p0 := Ps.min' hne0; have hp0 : p0 ∈ Ps := min'_mem Ps hne0
      have hc1 : (Ps.erase p0).card = 4 := by rw [card_erase_of_mem hp0, hPs5]
      have hne1 : (Ps.erase p0).Nonempty := Finset.card_pos.mp (by omega)
      let p1 := (Ps.erase p0).min' hne1; have hp1E : p1 ∈ Ps.erase p0 := min'_mem _ hne1
      have h01 : p0 < p1 := lt_of_le_of_ne (min'_le Ps p1 (mem_erase.mp hp1E).2) (mem_erase.mp hp1E).1.symm
      have hc2 : ((Ps.erase p0).erase p1).card = 3 := by rw [card_erase_of_mem hp1E, hc1]
      have hne2 : ((Ps.erase p0).erase p1).Nonempty := Finset.card_pos.mp (by omega)
      let p2 := ((Ps.erase p0).erase p1).min' hne2; have hp2E : p2 ∈ (Ps.erase p0).erase p1 := min'_mem _ hne2
      have h12 : p1 < p2 := lt_of_le_of_ne (min'_le _ p2 (mem_erase.mp hp2E).2) (mem_erase.mp hp2E).1.symm
      have hc3 : (((Ps.erase p0).erase p1).erase p2).card = 2 := by rw [card_erase_of_mem hp2E, hc2]
      have hne3 : (((Ps.erase p0).erase p1).erase p2).Nonempty := Finset.card_pos.mp (by omega)
      let p3 := (((Ps.erase p0).erase p1).erase p2).min' hne3; have hp3E : p3 ∈ ((Ps.erase p0).erase p1).erase p2 := min'_mem _ hne3
      have h23 : p2 < p3 := lt_of_le_of_ne (min'_le _ p3 (mem_erase.mp hp3E).2) (mem_erase.mp hp3E).1.symm
      have hc4 : ((((Ps.erase p0).erase p1).erase p2).erase p3).card = 1 := by rw [card_erase_of_mem hp3E, hc3]
      obtain ⟨p4, hp4_eq⟩ := Finset.card_eq_one.mp hc4
      have hp4E : p4 ∈ (((Ps.erase p0).erase p1).erase p2).erase p3 := hp4_eq.symm ▸ mem_singleton_self p4
      have h34 : p3 < p4 := lt_of_le_of_ne (min'_le _ p4 (mem_erase.mp hp4E).2) (mem_erase.mp hp4E).1.symm
      refine ⟨p0, p1, p2, p3, p4, h01, h12, h23, h34, ?_⟩
      rw [← insert_erase hp0, ← insert_erase hp1E, ← insert_erase hp2E, ← insert_erase hp3E, hp4_eq]
    obtain ⟨p0, p1, p2, p3, p4, h01, h12, h23, h34, hPeq⟩ := hex5
    have hmem : ∀ q ∈ ({p0, p1, p2, p3, p4} : Finset (Fin 10)), q ∈ Ps := fun q hq => hPeq.symm ▸ hq
    have hres := c5_unique_5clique p0 p1 p2 p3 p4 h01 h12 h23 h34
      (hPs_cl p0 (hmem p0 (by simp)) p1 (hmem p1 (by simp)) (ne_of_lt h01))
      (hPs_cl p0 (hmem p0 (by simp)) p2 (hmem p2 (by simp)) (ne_of_lt (lt_trans h01 h12)))
      (hPs_cl p0 (hmem p0 (by simp)) p3 (hmem p3 (by simp)) (ne_of_lt (lt_trans (lt_trans h01 h12) h23)))
      (hPs_cl p0 (hmem p0 (by simp)) p4 (hmem p4 (by simp)) (ne_of_lt (lt_trans (lt_trans (lt_trans h01 h12) h23) h34)))
      (hPs_cl p1 (hmem p1 (by simp)) p2 (hmem p2 (by simp)) (ne_of_lt h12))
      (hPs_cl p1 (hmem p1 (by simp)) p3 (hmem p3 (by simp)) (ne_of_lt (lt_trans h12 h23)))
      (hPs_cl p1 (hmem p1 (by simp)) p4 (hmem p4 (by simp)) (ne_of_lt (lt_trans (lt_trans h12 h23) h34)))
      (hPs_cl p2 (hmem p2 (by simp)) p3 (hmem p3 (by simp)) (ne_of_lt h23))
      (hPs_cl p2 (hmem p2 (by simp)) p4 (hmem p4 (by simp)) (ne_of_lt (lt_trans h23 h34)))
      (hPs_cl p3 (hmem p3 (by simp)) p4 (hmem p4 (by simp)) (ne_of_lt h34))
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hres; exact hPeq
  -- Extract the 5 blocks B i (i : Fin 5) corresponding to patterns 5 + i!
  have hB_ex : ∀ i : Fin 5, ∃ b ∈ Bs, patOf b = ⟨5 + i.1, by omega⟩ := fun i => by
    have hmem : (⟨5 + i.1, by omega⟩ : Fin 10) ∈ Ps := by
      rw [hPs_eq]; fin_cases i <;> simp
    exact mem_image.mp hmem
  let B : Fin 5 → Block13 := fun i => (hB_ex i).choose
  have hB_mem : ∀ i : Fin 5, B i ∈ Bs := fun i => (hB_ex i).choose_spec.1
  have hB_pat : ∀ i : Fin 5, patOf (B i) = ⟨5 + i.1, by omega⟩ := fun i => (hB_ex i).choose_spec.2
  -- Each B i has (c5Pat (5+i)).image emb (card 3) plus a unique 4th vertex x i!
  have hx_ex : ∀ i : Fin 5, ∃ x : Fin 13, B i = insert x ((c5Pat ⟨5 + i.1, by omega⟩).image emb) := fun i => by
    have hsub : (c5Pat ⟨5 + i.1, by omega⟩).image emb ⊆ B i := hB_pat i ▸ hpat_sub (B i) (hB_mem i)
    have hc3 : ((c5Pat ⟨5 + i.1, by omega⟩).image emb).card = 3 := by
      rw [card_image_of_injective _ hemb_inj]; exact c5Pat_t2_card3 i
    have hsd1 : (B i \ (c5Pat ⟨5 + i.1, by omega⟩).image emb).card = 1 := by
      have hsp := card_sdiff_add_card_inter (B i) ((c5Pat ⟨5 + i.1, by omega⟩).image emb)
      rw [Finset.inter_eq_right.mpr hsub, hc3, (mem_filter.mp (hBs_sub (hB_mem i))).2] at hsp; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd1
    refine ⟨x, ?_⟩
    ext u; constructor
    · intro hu
      by_cases hm : u ∈ (c5Pat ⟨5 + i.1, by omega⟩).image emb
      · exact mem_insert_of_mem hm
      · have hux : u = x := mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hu, hm⟩)
        rw [hux]; exact mem_insert_self x _
    · intro hu; rcases mem_insert.mp hu with hux | hm
      · rw [hux]; exact (mem_sdiff.mp (hx_eq.symm ▸ mem_singleton_self x)).1
      · exact hsub hm
  let x : Fin 5 → Fin 13 := fun i => (hx_ex i).choose
  have hB_eq : ∀ i : Fin 5, B i = insert (x i) ((c5Pat ⟨5 + i.1, by omega⟩).image emb) := fun i => (hx_ex i).choose_spec
  -- x i is outside V10? Wait: we only need x i ∉ (c5Pat (5+j)).image emb? Even simpler:
  -- Check that x i ∉ V10 because every vertex of V10 is in some t_k, and B i already hits EVERY t_k inside c5Pat (5+i)!
  have hx_nV10 : ∀ i : Fin 5, ∀ k : Fin 10, x i ≠ emb k := by
    intro i k hxk
    have hxBi : x i ∈ B i := by rw [hB_eq i]; simp
    have hsub_pat := hB_pat i ▸ hpat_sub (B i) (hB_mem i)
    -- Every emb k belongs to some t m; and B i ALREADY has a vertex of t m in c5Pat (5+i), distinct from x i!
    have hx_npat : x i ∉ (c5Pat ⟨5 + i.1, by omega⟩).image emb := by
      intro hmem
      have hcard : (B i).card = 3 := by
        rw [hB_eq i, insert_eq_of_mem hmem, card_image_of_injective _ hemb_inj]; exact c5Pat_t2_card3 i
      have := (mem_filter.mp (hBs_sub (hB_mem i))).2; omega
    have htm_ex : ∀ k0 : Fin 10, ∃ m : Fin 5, emb k0 ∈ t m ∧ ∃ k' ∈ c5Pat ⟨5 + i.1, by omega⟩, emb k' ∈ t m := by
      intro k0
      have hcov_pat : ∀ m : Fin 5, ∃ k' ∈ c5Pat ⟨5 + i.1, by omega⟩, emb k' ∈ t m := fun m => by
        obtain ⟨hc1, hc2, hc3⟩ := c5Pat_t2_mem i
        fin_cases i <;> fin_cases m
        all_goals first
          | exact ⟨⟨_, by omega⟩, hc1, by simp only [emb]; exact hv1 _⟩
          | exact ⟨⟨_, by omega⟩, hc1, by simp only [emb]; exact hv2 _⟩
          | exact ⟨⟨_, by omega⟩, hc2, by simp only [emb]; exact hv1 _⟩
          | exact ⟨⟨_, by omega⟩, hc2, by simp only [emb]; exact hv2 _⟩
          | exact ⟨⟨_, by omega⟩, hc3, by simp only [emb]; exact hw_in_ti _⟩
      by_cases hk5 : k0.1 < 5
      · refine ⟨⟨k0.1, hk5⟩, ?_, hcov_pat ⟨k0.1, hk5⟩⟩
        simp only [emb, hk5, ↓reduceDIte]; exact hv1 _
      · refine ⟨⟨k0.1 - 5, by omega⟩, ?_, hcov_pat ⟨k0.1 - 5, by omega⟩⟩
        simp only [emb, hk5, ↓reduceDIte]; exact hw_in_ti _
    obtain ⟨m, hm1, k', hk'p, hm2⟩ := htm_ex k
    have hkne : emb k' ≠ x i := fun h => hx_npat (h ▸ mem_image_of_mem emb hk'p)
    have hsub : ({x i, emb k'} : Block13) ⊆ B i ∩ t m :=
      insert_subset (mem_inter.mpr ⟨hxBi, hxk ▸ hm1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hsub_pat (mem_image_of_mem emb hk'p), hm2⟩))
    have := card_le_card hsub; rw [card_pair hkne.symm] at this
    have hne_bt : B i ≠ t m := fun h => by have h4 := (mem_filter.mp (hBs_sub (hB_mem i))).2; have h3 := (mem_filter.mp (ht m)).2; rw [h] at h4; omega
    have := hlin (B i) (mem_filter.mp (hBs_sub (hB_mem i))).1 (t m) (mem_filter.mp (ht m)).1 hne_bt; omega
  -- Show x 0 ≠ x 2 (since emb 2 = v 2 ∈ B 0 ∩ B 2)!
  have hx02 : x 0 ≠ x 2 := fun h => by
    have h2in0 : emb 2 ∈ B 0 := (hB_pat 0 ▸ hpat_sub (B 0) (hB_mem 0)) (mem_image_of_mem emb c5Pat_2_in_57.1)
    have h2in2 : emb 2 ∈ B 2 := (hB_pat 2 ▸ hpat_sub (B 2) (hB_mem 2)) (mem_image_of_mem emb c5Pat_2_in_57.2)
    have hx0in0 : x 0 ∈ B 0 := by rw [hB_eq 0]; simp
    have hx0in2 : x 0 ∈ B 2 := by rw [hB_eq 2, ← h]; simp
    have hsub : ({x 0, emb 2} : Block13) ⊆ B 0 ∩ B 2 :=
      insert_subset (mem_inter.mpr ⟨hx0in0, hx0in2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2in0, h2in2⟩))
    have := card_le_card hsub; rw [card_pair (hx_nV10 0 2)] at this
    have hB02 : B 0 ≠ B 2 := fun he => by have := congrArg patOf he; rw [hB_pat 0, hB_pat 2] at this; simp at this
    have := hlin (B 0) (mem_filter.mp (hBs_sub (hB_mem 0))).1 (B 2) (mem_filter.mp (hBs_sub (hB_mem 2))).1 hB02; omega
  -- So ∃ i : Fin 5, x i ≠ x (i + 1) (in fact i = 0 or i = 1)!
  have hex_i : ∃ i : Fin 5, x i ≠ x (i + 1) := by
    by_cases h01 : x 0 = x 1
    · exact ⟨1, h01 ▸ hx02⟩
    · exact ⟨0, h01⟩
  obtain ⟨i, hxi⟩ := hex_i
  refine ⟨B i, hB_mem i, B (i + 1), hB_mem (i + 1),
    fun he => by have := congrArg patOf he; rw [hB_pat i, hB_pat (i + 1)] at this; fin_cases i <;> simp at this, ?_⟩
  rw [hB_eq i, hB_eq (i + 1), Finset.disjoint_left]
  intro u hu1 hu2
  rcases mem_insert.mp hu1 with rfl | h1
  · rcases mem_insert.mp hu2 with h2 | h2
    · exact hxi h2
    · obtain ⟨k, _, hk⟩ := mem_image.mp h2; exact hx_nV10 i k hk.symm
  · rcases mem_insert.mp hu2 with h2 | h2
    · obtain ⟨k, _, hk⟩ := mem_image.mp h1; exact hx_nV10 (i + 1) k (hk.trans h2).symm
    · obtain ⟨k1, hk1, rfl⟩ := mem_image.mp h1; obtain ⟨k2, hk2, hk12⟩ := mem_image.mp h2
      have hkeq : k1 = k2 := hemb_inj hk12.symm; subst hkeq
      exact Finset.disjoint_left.mp (c5Pat_t2_disj i) hk1 hk2

end E19H44H2R1CaseA

open Finset

namespace E19H44H2R1CaseBC

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkT3 (L : Finset Block13) := L.filter fun b => b.card = 3
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private def RCBicol {α : Type*} [DecidableEq α] (S : Finset α) (R C : α → α → Prop) : Prop :=
  ∃ b : α → Bool,
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true))

private lemma fin3_ne_pair : ∀ a b d e : Fin 3, b ≠ d → b ≠ e → d ≠ e → a ≠ b → a = d ∨ a = e := by decide
private lemma fin3_prod_ne (a1 b1 a2 b2 : Fin 3) (h : ((a1.1 != a2.1) || (b1.1 != b2.1)) = true) : (a1, b1) ≠ (a2, b2) := by
  intro heq; cases heq; simp at h

private lemma fin3_other_two : ∀ x : Fin 3, ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := fun x => by
  fin_cases x
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/- Part 4: Case B (`hnodisj`, `2 <= k4`), parameterized by `hrc` (`rc_bicol_of_le5`). -/
private lemma caseB_solve {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (h12 : (mkL3 L).card ≤ 12)
    (hnodisj : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty)
    (hk4_ge2 : 2 ≤ (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card)
    (hrc : ∀ (S : Finset Block13) (R C : Block13 → Block13 → Prop),
      (∀ u v, R u v → R v u) → (∀ u v, C u v → C v u) → S.card ≤ 5 →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C b c → R c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → C a b → R b c → C c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C a b → R b c → C b c → False) →
      RCBicol S R C) :
    ∃ col : Block13 → Fin 8,
      ∀ a ∈ mkL3 L, ∀ b ∈ mkL3 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
  classical
  have hL3_part : mkL3 L = mkL4 L ∪ mkT3 L := by
    ext b; simp only [mkL3, mkL4, mkT3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, h3⟩; have h4 := hb4 b hbL; by_cases h : b.card = 4
      · exact Or.inl ⟨hbL, h⟩
      · exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj43 : Disjoint (mkL4 L) (mkT3 L) := Finset.disjoint_left.mpr fun b h4 h3 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hT3_le5 : (mkT3 L).card ≤ 5 := by
    rw [hL3_part, card_union_of_disjoint hdisj43, hn4] at h12; omega
  -- Extract w1 ≠ w2 with mkD4 L w1 = 4, mkD4 L w2 = 4
  let K4v := Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4
  have hK4v_ge2 : 2 ≤ K4v.card := hk4_ge2
  obtain ⟨w1, hw1K⟩ := Finset.card_pos.mp (by omega : 0 < K4v.card)
  obtain ⟨w2, hw2K, hw21⟩ := Finset.exists_mem_ne (by omega : 1 < K4v.card) w1
  have hw1_d : mkD4 L w1 = 4 := (mem_filter.mp hw1K).2
  have hw2_d : mkD4 L w2 = 4 := (mem_filter.mp hw2K).2
  let W1 := (mkL4 L).filter fun b => w1 ∈ b
  let W2 := (mkL4 L).filter fun b => w2 ∈ b
  have hW1c : W1.card = 4 := by
    have heq : W1 = L.filter fun b => b.card = 4 ∧ w1 ∈ b := by ext b; simp [W1, mkL4, and_assoc]
    rw [heq]; exact hw1_d
  have hW2c : W2.card = 4 := by
    have heq : W2 = L.filter fun b => b.card = 4 ∧ w2 ∈ b := by ext b; simp [W2, mkL4, and_assoc]
    rw [heq]; exact hw2_d
  have hW12_le1 : (W1 ∩ W2).card ≤ 1 := by
    by_contra h2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (W1 ∩ W2).card)
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < (W1 ∩ W2).card) a
    have ha1 := mem_filter.mp (mem_inter.mp ha).1; have ha2 := mem_filter.mp (mem_inter.mp ha).2
    have hb1 := mem_filter.mp (mem_inter.mp hb).1; have hb2 := mem_filter.mp (mem_inter.mp hb).2
    have hsub : ({w1, w2} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨ha1.2, hb1.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2.2, hb2.2⟩))
    have := card_le_card hsub; rw [card_pair hw21.symm] at this
    have := hlin a (mem_filter.mp ha1.1).1 b (mem_filter.mp hb1.1).1 hba.symm; omega
  have hW12_c1 : (W1 ∩ W2).card = 1 := by
    have hle7 : (W1 ∪ W2).card ≤ 7 := by
      rw [← hn4]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hu := card_union_add_card_inter W1 W2; omega
  obtain ⟨B12, hB12_eq⟩ := Finset.card_eq_one.mp hW12_c1
  have hB12_in : B12 ∈ W1 ∩ W2 := hB12_eq.symm ▸ mem_singleton_self B12
  have hB12_W1 : B12 ∈ W1 := (mem_inter.mp hB12_in).1
  have hB12_W2 : B12 ∈ W2 := (mem_inter.mp hB12_in).2
  have hB12_L4 : B12 ∈ mkL4 L := (mem_filter.mp hB12_W1).1
  have hw1_B12 : w1 ∈ B12 := (mem_filter.mp hB12_W1).2
  have hw2_B12 : w2 ∈ B12 := (mem_filter.mp hB12_W2).2
  have hW_union : W1 ∪ W2 = mkL4 L := eq_of_subset_of_card_le
    (union_subset (filter_subset _ _) (filter_subset _ _))
    (by have hu := card_union_add_card_inter W1 W2; omega)
  -- Enumerate Rs = W1.erase B12 (card 3) and Cs = W2.erase B12 (card 3)
  have hRsc : (W1.erase B12).card = 3 := by rw [card_erase_of_mem hB12_W1, hW1c]
  have hCsc : (W2.erase B12).card = 3 := by rw [card_erase_of_mem hB12_W2, hW2c]
  obtain ⟨r0, r1, r2, hr01, hr02, hr12, hRs_eq⟩ := Finset.card_eq_three.mp hRsc
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hCs_eq⟩ := Finset.card_eq_three.mp hCsc
  obtain ⟨R, hR_mem, hR_inj⟩ : ∃ R : Fin 3 → Block13, (∀ i, R i ∈ W1.erase B12) ∧ Function.Injective R :=
    ⟨fun i => match i with | 0 => r0 | 1 => r1 | 2 => r2,
     fun i => by fin_cases i <;> rw [hRs_eq] <;> simp,
     fun i j h => by fin_cases i <;> fin_cases j <;> dsimp only at h <;> first | rfl | exact absurd h hr01 | exact absurd h hr02 | exact absurd h hr12 | exact absurd h.symm hr01 | exact absurd h.symm hr02 | exact absurd h.symm hr12⟩
  obtain ⟨C, hC_mem, hC_inj⟩ : ∃ C : Fin 3 → Block13, (∀ j, C j ∈ W2.erase B12) ∧ Function.Injective C :=
    ⟨fun j => match j with | 0 => c0 | 1 => c1 | 2 => c2,
     fun j => by fin_cases j <;> rw [hCs_eq] <;> simp,
     fun i j h => by fin_cases i <;> fin_cases j <;> dsimp only at h <;> first | rfl | exact absurd h hc01 | exact absurd h hc02 | exact absurd h hc12 | exact absurd h.symm hc01 | exact absurd h.symm hc02 | exact absurd h.symm hc12⟩
  have hR_L4 : ∀ i : Fin 3, R i ∈ mkL4 L := fun i => (mem_filter.mp (mem_erase.mp (hR_mem i)).2).1
  have hC_L4 : ∀ j : Fin 3, C j ∈ mkL4 L := fun j => (mem_filter.mp (mem_erase.mp (hC_mem j)).2).1
  have hR_w1 : ∀ i : Fin 3, w1 ∈ R i := fun i => (mem_filter.mp (mem_erase.mp (hR_mem i)).2).2
  have hC_w2 : ∀ j : Fin 3, w2 ∈ C j := fun j => (mem_filter.mp (mem_erase.mp (hC_mem j)).2).2
  have hR_neB : ∀ i : Fin 3, R i ≠ B12 := fun i => (mem_erase.mp (hR_mem i)).1
  have hC_neB : ∀ j : Fin 3, C j ≠ B12 := fun j => (mem_erase.mp (hC_mem j)).1
  have hR_neC : ∀ i j : Fin 3, R i ≠ C j := fun i j h =>
    hR_neB i (mem_singleton.mp (hB12_eq ▸ mem_inter.mpr ⟨(mem_erase.mp (hR_mem i)).2, h ▸ (mem_erase.mp (hC_mem j)).2⟩))
  have hL4_cases : ∀ b ∈ mkL4 L, b = B12 ∨ (∃ i : Fin 3, b = R i) ∨ (∃ j : Fin 3, b = C j) := fun b hb => by
    have hRs_im : W1.erase B12 = Finset.univ.image R := (eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ => hR_mem i)
      (by rw [card_image_of_injective _ hR_inj, card_univ, Fintype.card_fin, hRsc])).symm
    have hCs_im : W2.erase B12 = Finset.univ.image C := (eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun j _ => hC_mem j)
      (by rw [card_image_of_injective _ hC_inj, card_univ, Fintype.card_fin, hCsc])).symm
    rw [← hW_union] at hb
    rcases mem_union.mp hb with h1 | h2
    · by_cases hB : b = B12
      · exact Or.inl hB
      · obtain ⟨i, _, rfl⟩ := mem_image.mp (hRs_im ▸ mem_erase.mpr ⟨hB, h1⟩)
        exact Or.inr (Or.inl ⟨i, rfl⟩)
    · by_cases hB : b = B12
      · exact Or.inl hB
      · obtain ⟨j, _, rfl⟩ := mem_image.mp (hCs_im ▸ mem_erase.mpr ⟨hB, h2⟩)
        exact Or.inr (Or.inr ⟨j, rfl⟩)
  -- Grid points g i j ∈ R i ∩ C j (opaque via obtain!)
  obtain ⟨g, hgR, hgC⟩ : ∃ g : Fin 3 → Fin 3 → Fin 13, (∀ i j, g i j ∈ R i) ∧ (∀ i j, g i j ∈ C j) :=
    ⟨fun i j => (hnodisj (R i) (hR_L4 i) (C j) (hC_L4 j)).choose,
     fun i j => (mem_inter.mp (hnodisj (R i) (hR_L4 i) (C j) (hC_L4 j)).choose_spec).1,
     fun i j => (mem_inter.mp (hnodisj (R i) (hR_L4 i) (C j) (hC_L4 j)).choose_spec).2⟩
  have hR_nw2 : ∀ i : Fin 3, w2 ∉ R i := fun i hw2 =>
    hR_neB i (mem_singleton.mp (hB12_eq ▸ mem_inter.mpr ⟨(mem_erase.mp (hR_mem i)).2, mem_filter.mpr ⟨hR_L4 i, hw2⟩⟩))
  have hC_nw1 : ∀ j : Fin 3, w1 ∉ C j := fun j hw1 =>
    hC_neB j (mem_singleton.mp (hB12_eq ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨hC_L4 j, hw1⟩, (mem_erase.mp (hC_mem j)).2⟩))
  have hg_nB12 : ∀ i j : Fin 3, g i j ∉ B12 := fun i j hB => by
    have hne : g i j ≠ w1 := fun h => hC_nw1 j (h ▸ hgC i j)
    have hsub : ({w1, g i j} : Block13) ⊆ B12 ∩ R i :=
      insert_subset (mem_inter.mpr ⟨hw1_B12, hR_w1 i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hB, hgR i j⟩))
    have := card_le_card hsub; rw [card_pair hne.symm] at this
    have := hlin B12 (mem_filter.mp hB12_L4).1 (R i) (mem_filter.mp (hR_L4 i)).1 (hR_neB i).symm; omega
  have hg_inj2 : ∀ i1 j1 i2 j2 : Fin 3, g i1 j1 = g i2 j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 heq
    have hi : i1 = i2 := by
      by_contra hne
      have hne_w1 : g i1 j1 ≠ w1 := fun h => hC_nw1 j1 (h ▸ hgC i1 j1)
      have hsub : ({w1, g i1 j1} : Block13) ⊆ R i1 ∩ R i2 :=
        insert_subset (mem_inter.mpr ⟨hR_w1 i1, hR_w1 i2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgR i1 j1, heq ▸ hgR i2 j2⟩))
      have := card_le_card hsub; rw [card_pair hne_w1.symm] at this
      have := hlin (R i1) (mem_filter.mp (hR_L4 i1)).1 (R i2) (mem_filter.mp (hR_L4 i2)).1 (fun h => hne (hR_inj h)); omega
    have hj : j1 = j2 := by
      by_contra hne
      have hne_w2 : g i1 j1 ≠ w2 := fun h => hR_nw2 i1 (h ▸ hgR i1 j1)
      have hsub : ({w2, g i1 j1} : Block13) ⊆ C j1 ∩ C j2 :=
        insert_subset (mem_inter.mpr ⟨hC_w2 j1, hC_w2 j2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgC i1 j1, heq ▸ hgC i2 j2⟩))
      have := card_le_card hsub; rw [card_pair hne_w2.symm] at this
      have := hlin (C j1) (mem_filter.mp (hC_L4 j1)).1 (C j2) (mem_filter.mp (hC_L4 j2)).1 (fun h => hne (hC_inj h)); omega
    exact ⟨hi, hj⟩
  have hg_inj : Function.Injective (fun p : Fin 3 × Fin 3 => g p.1 p.2) := fun ⟨i1, j1⟩ ⟨i2, j2⟩ h =>
    Prod.ext (hg_inj2 i1 j1 i2 j2 h).1 (hg_inj2 i1 j1 i2 j2 h).2
  let Grid : Block13 := Finset.univ.image (fun p : Fin 3 × Fin 3 => g p.1 p.2)
  have hGrid_c : Grid.card = 9 := by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_prod, Fintype.card_fin]
  have hdisj_BG : Disjoint B12 Grid := Finset.disjoint_left.mpr fun u huB huG => by
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp huG; exact hg_nB12 i j huB
  have hBG_univ : B12 ∪ Grid = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_union_of_disjoint hdisj_BG, (mem_filter.mp hB12_L4).2, hGrid_c, Fintype.card_fin])
  have h01_3 : (0 : Fin 3) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  have h02_3 : (0 : Fin 3) ≠ 2 := by intro h; have := congrArg Fin.val h; simp at this
  have h12_3 : (1 : Fin 3) ≠ 2 := by intro h; have := congrArg Fin.val h; simp at this
  have hR_eq : ∀ i : Fin 3, R i = {w1, g i 0, g i 1, g i 2} := fun i => by
    have hsub : ({w1, g i 0, g i 1, g i 2} : Block13) ⊆ R i :=
      insert_subset (hR_w1 i) (insert_subset (hgR i 0) (insert_subset (hgR i 1) (singleton_subset_iff.mpr (hgR i 2))))
    have hnw : ∀ j : Fin 3, w1 ≠ g i j := fun j h => hC_nw1 j (h ▸ hgC i j)
    have h01 : g i 0 ≠ g i 1 := fun h => h01_3 (hg_inj2 i 0 i 1 h).2
    have h02 : g i 0 ≠ g i 2 := fun h => h02_3 (hg_inj2 i 0 i 2 h).2
    have h12 : g i 1 ≠ g i 2 := fun h => h12_3 (hg_inj2 i 1 i 2 h).2
    have hc4 : ({w1, g i 0, g i 1, g i 2} : Block13).card = 4 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h|h); exact hnw 0 h; exact hnw 1 h; exact hnw 2 h),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact h01 h; exact h02 h),
          card_pair h12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc4, (mem_filter.mp (hR_L4 i)).2])).symm
  have hC_eq : ∀ j : Fin 3, C j = {w2, g 0 j, g 1 j, g 2 j} := fun j => by
    have hsub : ({w2, g 0 j, g 1 j, g 2 j} : Block13) ⊆ C j :=
      insert_subset (hC_w2 j) (insert_subset (hgC 0 j) (insert_subset (hgC 1 j) (singleton_subset_iff.mpr (hgC 2 j))))
    have hnw : ∀ i : Fin 3, w2 ≠ g i j := fun i h => hR_nw2 i (h ▸ hgR i j)
    have h01 : g 0 j ≠ g 1 j := fun h => h01_3 (hg_inj2 0 j 1 j h).1
    have h02 : g 0 j ≠ g 2 j := fun h => h02_3 (hg_inj2 0 j 2 j h).1
    have h12 : g 1 j ≠ g 2 j := fun h => h12_3 (hg_inj2 1 j 2 j h).1
    have hc4 : ({w2, g 0 j, g 1 j, g 2 j} : Block13).card = 4 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h|h); exact hnw 0 h; exact hnw 1 h; exact hnw 2 h),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact h01 h; exact h02 h),
          card_pair h12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc4, (mem_filter.mp (hC_L4 j)).2])).symm
  have hT3_le1_L4 : ∀ t ∈ mkT3 L, ∀ b ∈ mkL4 L, (t ∩ b).card ≤ 1 := fun t ht b hb =>
    hlin t (mem_filter.mp ht).1 b (mem_filter.mp hb).1
      (fun h => by subst h; have h3 := (mem_filter.mp ht).2; have h4 := (mem_filter.mp hb).2; omega)
  -- No triple in mkT3 L can contain w1 or w2!
  have hT3_nw1 : ∀ t ∈ mkT3 L, w1 ∉ t := fun t ht hw1t => by
    have hsub : t ⊆ {w1} := fun u hut => by
      by_contra huw1
      have hne : u ≠ w1 := fun h => huw1 (mem_singleton.mpr h)
      have huU : u ∈ B12 ∪ Grid := hBG_univ ▸ mem_univ u
      rcases mem_union.mp huU with huB | huG
      · have h2 : ({w1, u} : Block13) ⊆ t ∩ B12 := insert_subset (mem_inter.mpr ⟨hw1t, hw1_B12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hut, huB⟩))
        have := card_le_card h2; rw [card_pair hne.symm] at this; have := hT3_le1_L4 t ht B12 hB12_L4; omega
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp huG
        have h2 : ({w1, g i j} : Block13) ⊆ t ∩ R i := insert_subset (mem_inter.mpr ⟨hw1t, hR_w1 i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hut, hgR i j⟩))
        have := card_le_card h2; rw [card_pair hne.symm] at this; have := hT3_le1_L4 t ht (R i) (hR_L4 i); omega
    have := card_le_card hsub; rw [card_singleton, (mem_filter.mp ht).2] at this; omega
  have hT3_nw2 : ∀ t ∈ mkT3 L, w2 ∉ t := fun t ht hw2t => by
    have hsub : t ⊆ {w2} := fun u hut => by
      by_contra huw2
      have hne : u ≠ w2 := fun h => huw2 (mem_singleton.mpr h)
      have huU : u ∈ B12 ∪ Grid := hBG_univ ▸ mem_univ u
      rcases mem_union.mp huU with huB | huG
      · have h2 : ({w2, u} : Block13) ⊆ t ∩ B12 := insert_subset (mem_inter.mpr ⟨hw2t, hw2_B12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hut, huB⟩))
        have := card_le_card h2; rw [card_pair hne.symm] at this; have := hT3_le1_L4 t ht B12 hB12_L4; omega
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp huG
        have h2 : ({w2, g i j} : Block13) ⊆ t ∩ C j := insert_subset (mem_inter.mpr ⟨hw2t, hC_w2 j⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hut, hgC i j⟩))
        have := card_le_card h2; rw [card_pair hne.symm] at this; have := hT3_le1_L4 t ht (C j) (hC_L4 j); omega
    have := card_le_card hsub; rw [card_singleton, (mem_filter.mp ht).2] at this; omega
  -- Grid distinctness inside any t ∈ mkT3 L: two grid vertices in t have distinct rows AND distinct cols!
  have hT3_g_diff : ∀ t ∈ mkT3 L, ∀ i1 j1 i2 j2 : Fin 3, g i1 j1 ∈ t → g i2 j2 ∈ t → (i1, j1) ≠ (i2, j2) → i1 ≠ i2 ∧ j1 ≠ j2 := by
    intro t ht i1 j1 i2 j2 h1 h2 hne
    have hne_g : g i1 j1 ≠ g i2 j2 := fun h => hne (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    refine ⟨fun hi => ?_, fun hj => ?_⟩
    · subst hi
      have hsub : ({g i1 j1, g i1 j2} : Block13) ⊆ t ∩ R i1 :=
        insert_subset (mem_inter.mpr ⟨h1, hgR i1 j1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hgR i1 j2⟩))
      have := card_le_card hsub; rw [card_pair hne_g] at this; have := hT3_le1_L4 t ht (R i1) (hR_L4 i1); omega
    · subst hj
      have hsub : ({g i1 j1, g i2 j1} : Block13) ⊆ t ∩ C j1 :=
        insert_subset (mem_inter.mpr ⟨h1, hgC i1 j1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hgC i2 j1⟩))
      have := card_le_card hsub; rw [card_pair hne_g] at this; have := hT3_le1_L4 t ht (C j1) (hC_L4 j1); omega
  -- Partition mkT3 L into T0 (disjoint from B12) and T1 (hits B12)
  let T0 := (mkT3 L).filter fun t => Disjoint t B12
  let T1 := (mkT3 L).filter fun t => (t ∩ B12).Nonempty
  -- T0 structure: every t ∈ T0 is one of the 3 even or 3 odd transversals!
  let isEvenT0 : Block13 → Bool := fun t =>
    decide ((g 0 0 ∈ t ∧ g 1 1 ∈ t ∧ g 2 2 ∈ t) ∨
            (g 0 1 ∈ t ∧ g 1 2 ∈ t ∧ g 2 0 ∈ t) ∨
            (g 0 2 ∈ t ∧ g 1 0 ∈ t ∧ g 2 1 ∈ t))
  have hT0_class : ∀ t ∈ T0,
      (isEvenT0 t = true ∧ (t = {g 0 0, g 1 1, g 2 2} ∨ t = {g 0 1, g 1 2, g 2 0} ∨ t = {g 0 2, g 1 0, g 2 1})) ∨
      (isEvenT0 t = false ∧ (t = {g 0 0, g 1 2, g 2 1} ∨ t = {g 0 1, g 1 0, g 2 2} ∨ t = {g 0 2, g 1 1, g 2 0})) := by
    intro t ht0
    obtain ⟨ht, hdisj⟩ := mem_filter.mp ht0
    have ht_subG : t ⊆ Grid := fun u hu => by
      rcases mem_union.mp (hBG_univ ▸ mem_univ u) with hB | hG
      · exact absurd hB (Finset.disjoint_left.mp hdisj hu)
      · exact hG
    -- t hits each of R 0, R 1, R 2 at a grid point (else t ⊆ union of 2 rows, card <= 2 < 3)!
    have hhitR : ∀ i : Fin 3, ∃ j : Fin 3, g i j ∈ t := fun i => by
      by_contra hno; push Not at hno
      have hsub : t ⊆ (Finset.univ.erase i).biUnion fun i' => t ∩ R i' := fun u hu => by
        obtain ⟨⟨i', j'⟩, _, rfl⟩ := mem_image.mp (ht_subG hu)
        have hi' : i' ≠ i := fun h => hno j' (h ▸ hu)
        exact mem_biUnion.mpr ⟨i', mem_erase.mpr ⟨hi', mem_univ i'⟩, mem_inter.mpr ⟨hu, hgR i' j'⟩⟩
      have hle := le_trans (card_le_card hsub) card_biUnion_le
      have hle2 : ∑ i' ∈ Finset.univ.erase i, (t ∩ R i').card ≤ 2 := by
        calc ∑ i' ∈ Finset.univ.erase i, (t ∩ R i').card
            ≤ ∑ _i' ∈ Finset.univ.erase i, 1 := sum_le_sum fun i' _ => hT3_le1_L4 t ht (R i') (hR_L4 i')
          _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have h3 := (mem_filter.mp ht).2; omega
    obtain ⟨j0, hj0⟩ := hhitR 0; obtain ⟨j1, hj1⟩ := hhitR 1; obtain ⟨j2, hj2⟩ := hhitR 2
    have h01 := (hT3_g_diff t ht 0 j0 1 j1 hj0 hj1 (by simp)).2
    have h02 := (hT3_g_diff t ht 0 j0 2 j2 hj0 hj2 (by simp)).2
    have h12 := (hT3_g_diff t ht 1 j1 2 j2 hj1 hj2 (by simp)).2
    have hg01 : g 0 j0 ≠ g 1 j1 := fun h => h01_3 (hg_inj2 0 j0 1 j1 h).1
    have hg02 : g 0 j0 ≠ g 2 j2 := fun h => h02_3 (hg_inj2 0 j0 2 j2 h).1
    have hg12 : g 1 j1 ≠ g 2 j2 := fun h => h12_3 (hg_inj2 1 j1 2 j2 h).1
    have hteq : t = {g 0 j0, g 1 j1, g 2 j2} := (eq_of_subset_of_card_le
      (insert_subset hj0 (insert_subset hj1 (singleton_subset_iff.mpr hj2)))
      (by rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact hg01 h; exact hg02 h),
              card_pair hg12, (mem_filter.mp ht).2])).symm
    have hmem_iff : ∀ a b : Fin 3, g a b ∈ t ↔ (a = 0 ∧ b = j0) ∨ (a = 1 ∧ b = j1) ∨ (a = 2 ∧ b = j2) := fun a b => by
      rw [hteq]; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (h|h|h)
        · exact Or.inl (hg_inj2 _ _ _ _ h)
        · exact Or.inr (Or.inl (hg_inj2 _ _ _ _ h))
        · exact Or.inr (Or.inr (hg_inj2 _ _ _ _ h))
      · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;> try (first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12)
    · left; refine ⟨decide_eq_true (Or.inl ⟨hj0, hj1, hj2⟩), Or.inl hteq⟩
    · right; refine ⟨decide_eq_false (by simp only [hmem_iff]; decide), Or.inl hteq⟩
    · right; refine ⟨decide_eq_false (by simp only [hmem_iff]; decide), Or.inr (Or.inl hteq)⟩
    · left; refine ⟨decide_eq_true (Or.inr (Or.inl ⟨hj0, hj1, hj2⟩)), Or.inr (Or.inl hteq)⟩
    · left; refine ⟨decide_eq_true (Or.inr (Or.inr ⟨hj0, hj1, hj2⟩)), Or.inr (Or.inr hteq)⟩
    · right; refine ⟨decide_eq_false (by simp only [hmem_iff]; decide), Or.inr (Or.inr hteq)⟩
  have hT0_indep : ∀ t1 ∈ T0, ∀ t2 ∈ T0, t1 ≠ t2 → isEvenT0 t1 = isEvenT0 t2 → Disjoint t1 t2 := by
    intro t1 ht1 t2 ht2 hne heq
    have hdisj_g : ∀ a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3 : Fin 3,
        (a1, b1) ≠ (c1, d1) → (a1, b1) ≠ (c2, d2) → (a1, b1) ≠ (c3, d3) →
        (a2, b2) ≠ (c1, d1) → (a2, b2) ≠ (c2, d2) → (a2, b2) ≠ (c3, d3) →
        (a3, b3) ≠ (c1, d1) → (a3, b3) ≠ (c2, d2) → (a3, b3) ≠ (c3, d3) →
        Disjoint ({g a1 b1, g a2 b2, g a3 b3} : Block13) {g c1 d1, g c2 d2, g c3 d3} := by
      intro a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3 h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2
      rcases hu1 with rfl|rfl|rfl <;> rcases hu2 with h|h|h
      · exact h1 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h2 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h3 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h4 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h5 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h6 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h7 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h8 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
      · exact h9 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    rcases hT0_class t1 ht1 with ⟨he1, hc1⟩ | ⟨he1, hc1⟩ <;> rcases hT0_class t2 ht2 with ⟨he2, hc2⟩ | ⟨he2, hc2⟩
    · rcases hc1 with h1|h1|h1 <;> rcases hc2 with h2|h2|h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · exact absurd (h1.trans h2.symm) hne
    · rw [he1, he2] at heq; cases heq
    · rw [he1, he2] at heq; cases heq
    · rcases hc1 with h1|h1|h1 <;> rcases hc2 with h2|h2|h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
      · exact absurd (h1.trans h2.symm) hne
  -- T1 structure: every t ∈ T1 has 1 vertex in B12 and 2 grid vertices in distinct rows & cols, missing unique mr t, mc t!
  have hT1_struct : ∀ t ∈ T1, ∃ x ∈ B12, ∃ i1 j1 i2 j2 : Fin 3, i1 ≠ i2 ∧ j1 ≠ j2 ∧ t = {x, g i1 j1, g i2 j2} := by
    intro t ht1
    obtain ⟨ht, ⟨x, hx⟩⟩ := mem_filter.mp ht1
    obtain ⟨hxt, hxB⟩ := mem_inter.mp hx
    have h2 : (t.erase x).card = 2 := by rw [card_erase_of_mem hxt, (mem_filter.mp ht).2]
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h2
    have huE : u ∈ t.erase x := by rw [huv_eq]; simp
    have hvE : v ∈ t.erase x := by rw [huv_eq]; simp
    have huG : u ∈ Grid := by
      rcases mem_union.mp (hBG_univ ▸ mem_univ u) with huB | hG
      · have hsub : ({x, u} : Block13) ⊆ t ∩ B12 := insert_subset (mem_inter.mpr ⟨hxt, hxB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp huE).2, huB⟩))
        have := card_le_card hsub; rw [card_pair (mem_erase.mp huE).1.symm] at this; have := hT3_le1_L4 t ht B12 hB12_L4; omega
      · exact hG
    have hvG : v ∈ Grid := by
      rcases mem_union.mp (hBG_univ ▸ mem_univ v) with hvB | hG
      · have hsub : ({x, v} : Block13) ⊆ t ∩ B12 := insert_subset (mem_inter.mpr ⟨hxt, hxB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hvE).2, hvB⟩))
        have := card_le_card hsub; rw [card_pair (mem_erase.mp hvE).1.symm] at this; have := hT3_le1_L4 t ht B12 hB12_L4; omega
      · exact hG
    obtain ⟨⟨i1, j1⟩, _, rfl⟩ := mem_image.mp huG
    obtain ⟨⟨i2, j2⟩, _, rfl⟩ := mem_image.mp hvG
    have hdiff := hT3_g_diff t ht i1 j1 i2 j2 (mem_erase.mp huE).2 (mem_erase.mp hvE).2 (fun h => huv (congrArg (fun p : Fin 3 × Fin 3 => g p.1 p.2) h))
    exact ⟨x, hxB, i1, j1, i2, j2, hdiff.1, hdiff.2, by rw [← insert_erase hxt, huv_eq]⟩
  have hmiss_ex : ∀ t ∈ T1, (∃ r : Fin 3, Disjoint t (R r)) ∧ (∃ c : Fin 3, Disjoint t (C c)) := by
    intro t ht1
    obtain ⟨x, hxB, i1, j1, i2, j2, hi12, hj12, hteq⟩ := hT1_struct t ht1
    have h3r : ∃ r : Fin 3, r ≠ i1 ∧ r ≠ i2 := by
      obtain ⟨y, z, h1y, h1z, hyz⟩ := fin3_other_two i1
      by_cases h : i2 = y
      · exact ⟨z, h1z.symm, h ▸ hyz.symm⟩
      · exact ⟨y, h1y.symm, Ne.symm h⟩
    have h3c : ∃ c : Fin 3, c ≠ j1 ∧ c ≠ j2 := by
      obtain ⟨y, z, h1y, h1z, hyz⟩ := fin3_other_two j1
      by_cases h : j2 = y
      · exact ⟨z, h1z.symm, h ▸ hyz.symm⟩
      · exact ⟨y, h1y.symm, Ne.symm h⟩
    obtain ⟨r, hr1, hr2⟩ := h3r; obtain ⟨c, hc1, hc2⟩ := h3c
    have hxw1 : x ≠ w1 := fun h => hT3_nw1 t (mem_filter.mp ht1).1 (h ▸ hteq.symm ▸ by simp)
    have hxw2 : x ≠ w2 := fun h => hT3_nw2 t (mem_filter.mp ht1).1 (h ▸ hteq.symm ▸ by simp)
    refine ⟨⟨r, ?_⟩, ⟨c, ?_⟩⟩
    · rw [hteq, hR_eq r, Finset.disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2
      rcases hu1 with rfl|rfl|rfl <;> rcases hu2 with h|h|h|h
      · exact hxw1 h
      · exact hg_nB12 r 0 (h ▸ hxB)
      · exact hg_nB12 r 1 (h ▸ hxB)
      · exact hg_nB12 r 2 (h ▸ hxB)
      · exact hC_nw1 j1 (h ▸ hgC i1 j1)
      · exact hr1 ((hg_inj2 _ _ _ _ h).1).symm
      · exact hr1 ((hg_inj2 _ _ _ _ h).1).symm
      · exact hr1 ((hg_inj2 _ _ _ _ h).1).symm
      · exact hC_nw1 j2 (h ▸ hgC i2 j2)
      · exact hr2 ((hg_inj2 _ _ _ _ h).1).symm
      · exact hr2 ((hg_inj2 _ _ _ _ h).1).symm
      · exact hr2 ((hg_inj2 _ _ _ _ h).1).symm
    · rw [hteq, hC_eq c, Finset.disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2
      rcases hu1 with rfl|rfl|rfl <;> rcases hu2 with h|h|h|h
      · exact hxw2 h
      · exact hg_nB12 0 c (h ▸ hxB)
      · exact hg_nB12 1 c (h ▸ hxB)
      · exact hg_nB12 2 c (h ▸ hxB)
      · exact hR_nw2 i1 (h ▸ hgR i1 j1)
      · exact hc1 ((hg_inj2 _ _ _ _ h).2).symm
      · exact hc1 ((hg_inj2 _ _ _ _ h).2).symm
      · exact hc1 ((hg_inj2 _ _ _ _ h).2).symm
      · exact hR_nw2 i2 (h ▸ hgR i2 j2)
      · exact hc2 ((hg_inj2 _ _ _ _ h).2).symm
      · exact hc2 ((hg_inj2 _ _ _ _ h).2).symm
      · exact hc2 ((hg_inj2 _ _ _ _ h).2).symm
  obtain ⟨mr, hmr_disj⟩ : ∃ mr : Block13 → Fin 3, ∀ t ∈ T1, Disjoint t (R (mr t)) :=
    ⟨fun t => if h : t ∈ T1 then (hmiss_ex t h).1.choose else 0,
     fun t ht => by dsimp only; rw [dif_pos ht]; exact (hmiss_ex t ht).1.choose_spec⟩
  obtain ⟨mc, hmc_disj⟩ : ∃ mc : Block13 → Fin 3, ∀ t ∈ T1, Disjoint t (C (mc t)) :=
    ⟨fun t => if h : t ∈ T1 then (hmiss_ex t h).2.choose else 0,
     fun t ht => by dsimp only; rw [dif_pos ht]; exact (hmiss_ex t ht).2.choose_spec⟩
  -- Helper: any t ∈ T1 with mr t = r0 and mc t = c0 has its 2 grid points forming a diagonal of (Fin 3 \ {r0}) × (Fin 3 \ {c0})!
  have hT1_2x2 : ∀ t ∈ T1, ∀ r0 c0 : Fin 3, mr t = r0 → mc t = c0 →
      ∀ r1 r2 c1 c2 : Fin 3, r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ∃ x ∈ B12, t = {x, g r1 c1, g r2 c2} ∨ t = {x, g r1 c2, g r2 c1} := by
    intro t ht1 r0 c0 hmr hmc r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    obtain ⟨x, hxB, i1, j1, i2, j2, hi12, hj12, hteq⟩ := hT1_struct t ht1
    have hnr : ∀ i j : Fin 3, g i j ∈ t → i ≠ r0 := fun i j hgt hi =>
      Finset.disjoint_left.mp (hmr ▸ hmr_disj t ht1) hgt (hi ▸ hgR r0 j)
    have hnc : ∀ i j : Fin 3, g i j ∈ t → j ≠ c0 := fun i j hgt hj =>
      Finset.disjoint_left.mp (hmc ▸ hmc_disj t ht1) hgt (hj ▸ hgC i c0)
    have hi1_ne := hnr i1 j1 (hteq.symm ▸ by simp); have hi2_ne := hnr i2 j2 (hteq.symm ▸ by simp)
    have hj1_ne := hnc i1 j1 (hteq.symm ▸ by simp); have hj2_ne := hnc i2 j2 (hteq.symm ▸ by simp)
    have hi1_or := fin3_ne_pair i1 r0 r1 r2 hr01' hr02' hr12' hi1_ne
    have hi2_or := fin3_ne_pair i2 r0 r1 r2 hr01' hr02' hr12' hi2_ne
    have hj1_or := fin3_ne_pair j1 c0 c1 c2 hc01' hc02' hc12' hj1_ne
    have hj2_or := fin3_ne_pair j2 c0 c1 c2 hc01' hc02' hc12' hj2_ne
    refine ⟨x, hxB, ?_⟩
    rcases hi1_or with rfl|rfl <;> rcases hi2_or with rfl|rfl <;> try exact absurd rfl hi12
    · rcases hj1_or with rfl|rfl <;> rcases hj2_or with rfl|rfl <;> try exact absurd rfl hj12
      · exact Or.inl hteq
      · exact Or.inr hteq
    · rcases hj1_or with rfl|rfl <;> rcases hj2_or with rfl|rfl <;> try exact absurd rfl hj12
      · exact Or.inr (by rw [hteq]; ext u; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp))
      · exact Or.inl (by rw [hteq]; ext u; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp))
  -- Define R_rel, C_rel on T1 and verify ¬HasRCR, ¬HasCRC, ¬HasDoubleP3!
  let Rrel : Block13 → Block13 → Prop := fun a b => (a ∩ b).Nonempty ∧ mr a = mr b
  let Crel : Block13 → Block13 → Prop := fun a b => (a ∩ b).Nonempty ∧ mc a = mc b
  have hfin3_other := fin3_other_two
  have hno_same_diag : ∀ b c : Block13, b ∈ T1 → c ∈ T1 → b ≠ c →
      ∀ xb xc : Fin 13, ∀ p q : Fin 13, p ≠ q → b = {xb, p, q} → c = {xc, p, q} → False := by
    intro b c hb hc hne xb xc p q hpq hbe hce
    have hsub : ({p, q} : Block13) ⊆ b ∩ c :=
      insert_subset (mem_inter.mpr ⟨hbe.symm ▸ by simp, hce.symm ▸ by simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbe.symm ▸ by simp, hce.symm ▸ by simp⟩))
    have := card_le_card hsub; rw [card_pair hpq] at this
    have := hlin b (mem_filter.mp (mem_filter.mp hb).1).1 c (mem_filter.mp (mem_filter.mp hc).1).1 hne; omega
  have hDP3 : ∀ a ∈ T1, ∀ b ∈ T1, ∀ c ∈ T1, a ≠ b → a ≠ c → b ≠ c →
      Rrel a b → Crel a b → Rrel b c → Crel b c → False := by
    intro a ha b hb c hc hab hac hbc hRab hCab hRbc hCbc
    obtain ⟨r1, r2, hr01', hr02', hr12'⟩ := hfin3_other (mr a)
    obtain ⟨c1, c2, hc01', hc02', hc12'⟩ := hfin3_other (mc a)
    obtain ⟨xa, _, hca⟩ := hT1_2x2 a ha (mr a) (mc a) rfl rfl r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    obtain ⟨xb, _, hcb⟩ := hT1_2x2 b hb (mr a) (mc a) hRab.2.symm hCab.2.symm r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    obtain ⟨xc, _, hcc⟩ := hT1_2x2 c hc (mr a) (mc a) (hRbc.2.symm.trans hRab.2.symm) (hCbc.2.symm.trans hCab.2.symm) r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    have hne1 : g r1 c1 ≠ g r2 c2 := fun h => hr12' ((hg_inj2 _ _ _ _ h).1)
    have hne2 : g r1 c2 ≠ g r2 c1 := fun h => hr12' ((hg_inj2 _ _ _ _ h).1)
    rcases hca with hae|hae <;> rcases hcb with hbe|hbe <;> rcases hcc with hce|hce
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne1 hae hbe
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne1 hae hbe
    · exact hno_same_diag a c ha hc hac xa xc _ _ hne1 hae hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne2 hbe hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne1 hbe hce
    · exact hno_same_diag a c ha hc hac xa xc _ _ hne2 hae hce
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne2 hae hbe
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne2 hae hbe
  have hRCR : ∀ a ∈ T1, ∀ b ∈ T1, ∀ c ∈ T1, a ≠ b → a ≠ c → b ≠ c →
      Rrel a b → Crel b c → Rrel c a → False := by
    intro a ha b hb c hc hab hac hbc hRab hCbc hRca
    have hmr_b : mr b = mr a := hRab.2.symm
    have hmr_c : mr c = mr a := hRca.2
    have hmc_c : mc c = mc b := hCbc.2.symm
    obtain ⟨r1, r2, hr01', hr02', hr12'⟩ := hfin3_other (mr a)
    obtain ⟨c1, c2, hc01', hc02', hc12'⟩ := hfin3_other (mc b)
    obtain ⟨xb, hxbB, hcb⟩ := hT1_2x2 b hb (mr a) (mc b) hmr_b rfl r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    obtain ⟨xc, hxcB, hcc⟩ := hT1_2x2 c hc (mr a) (mc b) hmr_c hmc_c r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    have hne1 : g r1 c1 ≠ g r2 c2 := fun h => hr12' ((hg_inj2 _ _ _ _ h).1)
    have hne2 : g r1 c2 ≠ g r2 c1 := fun h => hr12' ((hg_inj2 _ _ _ _ h).1)
    -- b and c must be the two opposite diagonals of {r1, r2} × {c1, c2}, and since (b ∩ c).Nonempty they share xb = xc!
    have hkill_rcr : ∀ d1 d2 : Block13, d1 ∈ T1 → d2 ∈ T1 → a ≠ d1 → a ≠ d2 →
        (a ∩ d1).Nonempty → (a ∩ d2).Nonempty → (d1 ∩ d2).Nonempty →
        ∀ x1 x2 : Fin 13, x1 ∈ B12 → x2 ∈ B12 →
        d1 = {x1, g r1 c1, g r2 c2} → d2 = {x2, g r1 c2, g r2 c1} → False := by
      intro d1 d2 hd1 hd2 ha1 ha2 hi1 hi2 hi12 x1 x2 hx1B hx2B hd1e hd2e
      have hx12 : x1 = x2 := by
        obtain ⟨u, hu⟩ := hi12; obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        rw [hd1e] at hu1; rw [hd2e] at hu2; simp only [mem_insert, mem_singleton] at hu1 hu2
        rcases hu1 with rfl|rfl|rfl <;> rcases hu2 with h|h|h
        · exact h
        · exact absurd (h ▸ hx1B) (hg_nB12 r1 c2)
        · exact absurd (h ▸ hx1B) (hg_nB12 r2 c1)
        · exact absurd (h.symm ▸ hx2B) (hg_nB12 r1 c1)
        · exact absurd ((hg_inj2 _ _ _ _ h).2) hc12'
        · exact absurd ((hg_inj2 _ _ _ _ h).1) hr12'
        · exact absurd (h.symm ▸ hx2B) (hg_nB12 r2 c2)
        · exact absurd ((hg_inj2 _ _ _ _ h).1) hr12'.symm
        · exact absurd ((hg_inj2 _ _ _ _ h).2) hc12'.symm
      subst hx12
      obtain ⟨xa, hxaB, i1, j1, i2, j2, hi12a, hj12a, hae⟩ := hT1_struct a ha
      have hg1a : g i1 j1 ∈ a := by rw [hae]; simp
      have hg2a : g i2 j2 ∈ a := by rw [hae]; simp
      have ha_nr : i1 ≠ mr a ∧ i2 ≠ mr a :=
        ⟨fun h => Finset.disjoint_left.mp (hmr_disj a ha) hg1a (h ▸ hgR i1 j1),
         fun h => Finset.disjoint_left.mp (hmr_disj a ha) hg2a (h ▸ hgR i2 j2)⟩
      by_cases hx1a : x1 ∈ a
      · -- x1 ∈ a ∩ d1 ∩ d2, so a misses all 4 grid points of d1 and d2 -> both grid points of a are in col (mc b)!
        have hmiss_d : ∀ d ∈ T1, a ≠ d → x1 ∈ d → ∀ u ∈ d, u ≠ x1 → u ∉ a := fun d hd had hx1d u hud hux hua => by
          have hsub : ({x1, u} : Block13) ⊆ a ∩ d := insert_subset (mem_inter.mpr ⟨hx1a, hx1d⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hua, hud⟩))
          have := card_le_card hsub; rw [card_pair hux.symm] at this
          have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 d (mem_filter.mp (mem_filter.mp hd).1).1 had; omega
        have hnot4 : g r1 c1 ∉ a ∧ g r2 c2 ∉ a ∧ g r1 c2 ∉ a ∧ g r2 c1 ∉ a :=
          ⟨hmiss_d d1 hd1 ha1 (hd1e.symm ▸ by simp) (g r1 c1) (hd1e.symm ▸ by simp) (fun h => hg_nB12 r1 c1 (h ▸ hx1B)),
           hmiss_d d1 hd1 ha1 (hd1e.symm ▸ by simp) (g r2 c2) (hd1e.symm ▸ by simp) (fun h => hg_nB12 r2 c2 (h ▸ hx1B)),
           hmiss_d d2 hd2 ha2 (hd2e.symm ▸ by simp) (g r1 c2) (hd2e.symm ▸ by simp) (fun h => hg_nB12 r1 c2 (h ▸ hx1B)),
           hmiss_d d2 hd2 ha2 (hd2e.symm ▸ by simp) (g r2 c1) (hd2e.symm ▸ by simp) (fun h => hg_nB12 r2 c1 (h ▸ hx1B))⟩
        have hcol_eq : ∀ i j : Fin 3, i ≠ mr a → g i j ∈ a → j = mc b := fun i j hi hga => by
          by_contra hnc
          rcases fin3_ne_pair i (mr a) r1 r2 hr01' hr02' hr12' hi with rfl|rfl <;>
          rcases fin3_ne_pair j (mc b) c1 c2 hc01' hc02' hc12' hnc with rfl|rfl
          · exact hnot4.1 hga
          · exact hnot4.2.2.1 hga
          · exact hnot4.2.2.2 hga
          · exact hnot4.2.1 hga
        exact hj12a ((hcol_eq i1 j1 ha_nr.1 (hae.symm ▸ by simp)).trans (hcol_eq i2 j2 ha_nr.2 (hae.symm ▸ by simp)).symm)
      · -- x1 ∉ a: a hits d1 at p ∈ {g r1 c1, g r2 c2} and d2 at q ∈ {g r1 c2, g r2 c1}, sharing row or col!
        obtain ⟨p, hp⟩ := hi1; obtain ⟨hpa, hp1⟩ := mem_inter.mp hp
        obtain ⟨q, hq⟩ := hi2; obtain ⟨hqa, hq2⟩ := mem_inter.mp hq
        rw [hd1e] at hp1; rw [hd2e] at hq2; simp only [mem_insert, mem_singleton] at hp1 hq2
        rcases hp1 with rfl|rfl|rfl
        · exact hx1a hpa
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r1 c2 hpa hqa (by simp [hc12'])).1 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r2 c1 hpa hqa (by simp [hr12'])).2 rfl
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r1 c2 hpa hqa (by simp [hr12'.symm])).2 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r2 c1 hpa hqa (by simp [hc12'.symm])).1 rfl
    rcases hcb with hbe|hbe <;> rcases hcc with hce|hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne1 hbe hce
    · exact hkill_rcr b c hb hc hab hac hRab.1 (inter_comm c a ▸ hRca.1) hCbc.1 xb xc hxbB hxcB hbe hce
    · exact hkill_rcr c b hc hb hac hab (inter_comm c a ▸ hRca.1) hRab.1 (inter_comm b c ▸ hCbc.1) xc xb hxcB hxbB hce hbe
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne2 hbe hce
  have hCRC : ∀ a ∈ T1, ∀ b ∈ T1, ∀ c ∈ T1, a ≠ b → a ≠ c → b ≠ c →
      Crel a b → Rrel b c → Crel c a → False := by
    intro a ha b hb c hc hab hac hbc hCab hRbc hCca
    have hmc_b : mc b = mc a := hCab.2.symm
    have hmc_c : mc c = mc a := hCca.2
    have hmr_c : mr c = mr b := hRbc.2.symm
    obtain ⟨r1, r2, hr01', hr02', hr12'⟩ := hfin3_other (mr b)
    obtain ⟨c1, c2, hc01', hc02', hc12'⟩ := hfin3_other (mc a)
    obtain ⟨xb, hxbB, hcb⟩ := hT1_2x2 b hb (mr b) (mc a) rfl hmc_b r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    obtain ⟨xc, hxcB, hcc⟩ := hT1_2x2 c hc (mr b) (mc a) hmr_c hmc_c r1 r2 c1 c2 hr01' hr02' hr12' hc01' hc02' hc12'
    have hne1 : g r1 c1 ≠ g r2 c2 := fun h => hr12' ((hg_inj2 _ _ _ _ h).1)
    have hne2 : g r1 c2 ≠ g r2 c1 := fun h => hr12' ((hg_inj2 _ _ _ _ h).1)
    have hkill_crc : ∀ d1 d2 : Block13, d1 ∈ T1 → d2 ∈ T1 → a ≠ d1 → a ≠ d2 →
        (a ∩ d1).Nonempty → (a ∩ d2).Nonempty → (d1 ∩ d2).Nonempty →
        ∀ x1 x2 : Fin 13, x1 ∈ B12 → x2 ∈ B12 →
        d1 = {x1, g r1 c1, g r2 c2} → d2 = {x2, g r1 c2, g r2 c1} → False := by
      intro d1 d2 hd1 hd2 ha1 ha2 hi1 hi2 hi12 x1 x2 hx1B hx2B hd1e hd2e
      have hx12 : x1 = x2 := by
        obtain ⟨u, hu⟩ := hi12; obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        rw [hd1e] at hu1; rw [hd2e] at hu2; simp only [mem_insert, mem_singleton] at hu1 hu2
        rcases hu1 with rfl|rfl|rfl <;> rcases hu2 with h|h|h
        · exact h
        · exact absurd (h ▸ hx1B) (hg_nB12 r1 c2)
        · exact absurd (h ▸ hx1B) (hg_nB12 r2 c1)
        · exact absurd (h.symm ▸ hx2B) (hg_nB12 r1 c1)
        · exact absurd ((hg_inj2 _ _ _ _ h).2) hc12'
        · exact absurd ((hg_inj2 _ _ _ _ h).1) hr12'
        · exact absurd (h.symm ▸ hx2B) (hg_nB12 r2 c2)
        · exact absurd ((hg_inj2 _ _ _ _ h).1) hr12'.symm
        · exact absurd ((hg_inj2 _ _ _ _ h).2) hc12'.symm
      subst hx12
      obtain ⟨xa, hxaB, i1, j1, i2, j2, hi12a, hj12a, hae⟩ := hT1_struct a ha
      have hg1a : g i1 j1 ∈ a := by rw [hae]; simp
      have hg2a : g i2 j2 ∈ a := by rw [hae]; simp
      have ha_nc : j1 ≠ mc a ∧ j2 ≠ mc a :=
        ⟨fun h => Finset.disjoint_left.mp (hmc_disj a ha) hg1a (h ▸ hgC i1 j1),
         fun h => Finset.disjoint_left.mp (hmc_disj a ha) hg2a (h ▸ hgC i2 j2)⟩
      by_cases hx1a : x1 ∈ a
      · have hmiss_d : ∀ d ∈ T1, a ≠ d → x1 ∈ d → ∀ u ∈ d, u ≠ x1 → u ∉ a := fun d hd had hx1d u hud hux hua => by
          have hsub : ({x1, u} : Block13) ⊆ a ∩ d := insert_subset (mem_inter.mpr ⟨hx1a, hx1d⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hua, hud⟩))
          have := card_le_card hsub; rw [card_pair hux.symm] at this
          have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 d (mem_filter.mp (mem_filter.mp hd).1).1 had; omega
        have hnot4 : g r1 c1 ∉ a ∧ g r2 c2 ∉ a ∧ g r1 c2 ∉ a ∧ g r2 c1 ∉ a :=
          ⟨hmiss_d d1 hd1 ha1 (hd1e.symm ▸ by simp) (g r1 c1) (hd1e.symm ▸ by simp) (fun h => hg_nB12 r1 c1 (h ▸ hx1B)),
           hmiss_d d1 hd1 ha1 (hd1e.symm ▸ by simp) (g r2 c2) (hd1e.symm ▸ by simp) (fun h => hg_nB12 r2 c2 (h ▸ hx1B)),
           hmiss_d d2 hd2 ha2 (hd2e.symm ▸ by simp) (g r1 c2) (hd2e.symm ▸ by simp) (fun h => hg_nB12 r1 c2 (h ▸ hx1B)),
           hmiss_d d2 hd2 ha2 (hd2e.symm ▸ by simp) (g r2 c1) (hd2e.symm ▸ by simp) (fun h => hg_nB12 r2 c1 (h ▸ hx1B))⟩
        have hrow_eq : ∀ i j : Fin 3, j ≠ mc a → g i j ∈ a → i = mr b := fun i j hj hga => by
          by_contra hnr
          rcases fin3_ne_pair i (mr b) r1 r2 hr01' hr02' hr12' hnr with rfl|rfl <;>
          rcases fin3_ne_pair j (mc a) c1 c2 hc01' hc02' hc12' hj with rfl|rfl
          · exact hnot4.1 hga
          · exact hnot4.2.2.1 hga
          · exact hnot4.2.2.2 hga
          · exact hnot4.2.1 hga
        exact hi12a ((hrow_eq i1 j1 ha_nc.1 (hae.symm ▸ by simp)).trans (hrow_eq i2 j2 ha_nc.2 (hae.symm ▸ by simp)).symm)
      · obtain ⟨p, hp⟩ := hi1; obtain ⟨hpa, hp1⟩ := mem_inter.mp hp
        obtain ⟨q, hq⟩ := hi2; obtain ⟨hqa, hq2⟩ := mem_inter.mp hq
        rw [hd1e] at hp1; rw [hd2e] at hq2; simp only [mem_insert, mem_singleton] at hp1 hq2
        rcases hp1 with rfl|rfl|rfl
        · exact hx1a hpa
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r1 c2 hpa hqa (by simp [hc12'])).1 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r2 c1 hpa hqa (by simp [hr12'])).2 rfl
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r1 c2 hpa hqa (by simp [hr12'.symm])).2 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r2 c1 hpa hqa (by simp [hc12'.symm])).1 rfl
    rcases hcb with hbe|hbe <;> rcases hcc with hce|hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne1 hbe hce
    · exact hkill_crc b c hb hc hab hac hCab.1 (inter_comm c a ▸ hCca.1) hRbc.1 xb xc hxbB hxcB hbe hce
    · exact hkill_crc c b hc hb hac hab (inter_comm c a ▸ hCca.1) hCab.1 (inter_comm b c ▸ hRbc.1) xc xb hxcB hxbB hce hbe
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne2 hbe hce
  obtain ⟨bf, hbfR, hbfC⟩ := hrc T1 Rrel Crel
    (fun u v ⟨hi, he⟩ => ⟨inter_comm u v ▸ hi, he.symm⟩)
    (fun u v ⟨hi, he⟩ => ⟨inter_comm u v ▸ hi, he.symm⟩)
    (le_trans (card_le_card (filter_subset _ _)) hT3_le5)
    hRCR hCRC hDP3
  -- Assemble the 8-coloring of mkL3 L!
  let col : Block13 → Fin 8 := fun b =>
    if b = B12 then 0
    else if b = R 0 then 1 else if b = R 1 then 2 else if b = R 2 then 3
    else if b = C 0 then 4 else if b = C 1 then 5 else if b = C 2 then 6
    else if b ∈ T0 then (if isEvenT0 b then 0 else 7)
    else if bf b then ⟨4 + (mc b).1, by omega⟩ else ⟨1 + (mr b).1, by omega⟩
  have hcol_B12 : col B12 = 0 := by simp only [col, ↓reduceIte]
  have hcol_R : ∀ i : Fin 3, col (R i) = ⟨1 + i.1, by omega⟩ := fun i => by
    fin_cases i
    · change col (R 0) = 1; simp only [col, if_neg (hR_neB 0), ↓reduceIte]
    · change col (R 1) = 2; simp only [col, if_neg (hR_neB 1), if_neg (fun h => h01_3 (hR_inj h).symm), ↓reduceIte]
    · change col (R 2) = 3; simp only [col, if_neg (hR_neB 2), if_neg (fun h => h02_3 (hR_inj h).symm), if_neg (fun h => h12_3 (hR_inj h).symm), ↓reduceIte]
  have hcol_C : ∀ j : Fin 3, col (C j) = ⟨4 + j.1, by omega⟩ := fun j => by
    fin_cases j
    · change col (C 0) = 4; simp only [col, if_neg (hC_neB 0), if_neg (hR_neC 0 0).symm, if_neg (hR_neC 1 0).symm, if_neg (hR_neC 2 0).symm, ↓reduceIte]
    · change col (C 1) = 5; simp only [col, if_neg (hC_neB 1), if_neg (hR_neC 0 1).symm, if_neg (hR_neC 1 1).symm, if_neg (hR_neC 2 1).symm, if_neg (fun h => h01_3 (hC_inj h).symm), ↓reduceIte]
    · change col (C 2) = 6; simp only [col, if_neg (hC_neB 2), if_neg (hR_neC 0 2).symm, if_neg (hR_neC 1 2).symm, if_neg (hR_neC 2 2).symm, if_neg (fun h => h02_3 (hC_inj h).symm), if_neg (fun h => h12_3 (hC_inj h).symm), ↓reduceIte]
  have hcol_T0 : ∀ t ∈ T0, col t = if isEvenT0 t then 0 else 7 := fun t ht0 => by
    have ht := (mem_filter.mp ht0).1
    have hn4' : ∀ b ∈ mkL4 L, t ≠ b := fun b hb h => by subst h; have h3 := (mem_filter.mp ht).2; have h4 := (mem_filter.mp hb).2; omega
    simp only [col, if_neg (hn4' B12 hB12_L4), if_neg (hn4' (R 0) (hR_L4 0)), if_neg (hn4' (R 1) (hR_L4 1)), if_neg (hn4' (R 2) (hR_L4 2)),
      if_neg (hn4' (C 0) (hC_L4 0)), if_neg (hn4' (C 1) (hC_L4 1)), if_neg (hn4' (C 2) (hC_L4 2)), if_pos ht0]
  have hcol_T1 : ∀ t ∈ T1, col t = if bf t then ⟨4 + (mc t).1, by omega⟩ else ⟨1 + (mr t).1, by omega⟩ := fun t ht1 => by
    have ht := (mem_filter.mp ht1).1
    have hn4' : ∀ b ∈ mkL4 L, t ≠ b := fun b hb h => by subst h; have h3 := (mem_filter.mp ht).2; have h4 := (mem_filter.mp hb).2; omega
    have hnT0 : t ∉ T0 := fun h => by
      obtain ⟨u, hu⟩ := (mem_filter.mp ht1).2
      exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hu).1 (mem_inter.mp hu).2
    simp only [col, if_neg (hn4' B12 hB12_L4), if_neg (hn4' (R 0) (hR_L4 0)), if_neg (hn4' (R 1) (hR_L4 1)), if_neg (hn4' (R 2) (hR_L4 2)),
      if_neg (hn4' (C 0) (hC_L4 0)), if_neg (hn4' (C 1) (hC_L4 1)), if_neg (hn4' (C 2) (hC_L4 2)), if_neg hnT0]
  have hT3_part : ∀ t ∈ mkT3 L, t ∈ T0 ∨ t ∈ T1 := fun t ht => by
    by_cases h : (t ∩ B12).Nonempty
    · exact Or.inr (mem_filter.mpr ⟨ht, h⟩)
    · exact Or.inl (mem_filter.mpr ⟨ht, Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩)
  refine ⟨col, fun a ha b hb hab hi => ?_⟩
  rw [hL3_part] at ha hb
  have hpair_check : ∀ u ∈ mkL4 L, ∀ v ∈ mkT3 L, (u ∩ v).Nonempty → col u ≠ col v := by
    intro u hu v hv huv
    rcases hT3_part v hv with hv0 | hv1
    · rw [hcol_T0 v hv0]
      rcases hL4_cases u hu with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨z, hz⟩ := huv; exact absurd (mem_inter.mp hz).1 (Finset.disjoint_left.mp (mem_filter.mp hv0).2 (mem_inter.mp hz).2)
      · rw [hcol_R i]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [hcol_C j]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · rw [hcol_T1 v hv1]
      rcases hL4_cases u hu with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [hcol_B12]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · rw [hcol_R i]; split_ifs
        · intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · intro h; have he : i = mr v := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          obtain ⟨z, hz⟩ := huv
          exact Finset.disjoint_left.mp (he ▸ hmr_disj v hv1) (mem_inter.mp hz).2 (mem_inter.mp hz).1
      · rw [hcol_C j]; split_ifs
        · intro h; have he : j = mc v := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          obtain ⟨z, hz⟩ := huv
          exact Finset.disjoint_left.mp (he ▸ hmc_disj v hv1) (mem_inter.mp hz).2 (mem_inter.mp hz).1
        · intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rcases mem_union.mp ha with ha4 | ha3 <;> rcases mem_union.mp hb with hb4 | hb3
  · rcases hL4_cases a ha4 with rfl | ⟨i1, rfl⟩ | ⟨j1, rfl⟩ <;> rcases hL4_cases b hb4 with rfl | ⟨i2, rfl⟩ | ⟨j2, rfl⟩
    · exact absurd rfl hab
    · rw [hcol_B12, hcol_R i2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [hcol_B12, hcol_C j2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [hcol_R i1, hcol_B12]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [hcol_R i1, hcol_R i2]; intro h; exact hab (congrArg R (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · rw [hcol_R i1, hcol_C j2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [hcol_C j1, hcol_B12]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [hcol_C j1, hcol_R i2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [hcol_C j1, hcol_C j2]; intro h; exact hab (congrArg C (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  · exact hpair_check a ha4 b hb3 hi
  · exact (hpair_check b hb4 a ha3 (inter_comm a b ▸ hi)).symm
  · rcases hT3_part a ha3 with ha0 | ha1 <;> rcases hT3_part b hb3 with hb0 | hb1
    · rw [hcol_T0 a ha0, hcol_T0 b hb0]
      by_cases he : isEvenT0 a = isEvenT0 b
      · obtain ⟨z, hz⟩ := hi
        exact absurd (mem_inter.mp hz).2 (Finset.disjoint_left.mp (hT0_indep a ha0 b hb0 hab he) (mem_inter.mp hz).1)
      · cases h1 : isEvenT0 a <;> cases h2 : isEvenT0 b <;> simp [h1, h2] at he ⊢
    · rw [hcol_T0 a ha0, hcol_T1 b hb1]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · rw [hcol_T1 a ha1, hcol_T0 b hb0]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · rw [hcol_T1 a ha1, hcol_T1 b hb1]
      cases h1 : bf a <;> cases h2 : bf b
      · simp only [Bool.false_eq_true, ↓reduceIte]; intro h
        have hmr : mr a = mr b := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        exact hbfR a ha1 b hb1 hab ⟨hi, hmr⟩ ⟨h1, h2⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [Bool.false_eq_true, ↓reduceIte]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [↓reduceIte]; intro h
        have hmc : mc a = mc b := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        exact hbfC a ha1 b hb1 hab ⟨hi, hmc⟩ ⟨h1, h2⟩

end E19H44H2R1CaseBC

open Finset

namespace E19H44H2R1CaseC

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkT3 (L : Finset Block13) := L.filter fun b => b.card = 3
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private def RCBicol {α : Type*} [DecidableEq α] (S : Finset α) (R C : α → α → Prop) : Prop :=
  ∃ b : α → Bool,
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true))

private lemma fin3_ne_pair : ∀ a b d e : Fin 3, b ≠ d → b ≠ e → d ≠ e → a ≠ b → a = d ∨ a = e := by decide
private lemma fin3_prod_ne (a1 b1 a2 b2 : Fin 3) (h : ((a1.1 != a2.1) || (b1.1 != b2.1)) = true) : (a1, b1) ≠ (a2, b2) := by
  intro heq; cases heq; simp at h
private lemma fin3_other_two : ∀ x : Fin 3, ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := fun x => by
  fin_cases x
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma fin8_1add_inj {a b : Fin 3} (h : (⟨1 + a.1, by omega⟩ : Fin 8) = ⟨1 + b.1, by omega⟩) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
private lemma fin8_4add_inj {a b : Fin 3} (h : (⟨4 + a.1, by omega⟩ : Fin 8) = ⟨4 + b.1, by omega⟩) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
private lemma fin8_1add_ne_4add (a b : Fin 3) : (⟨1 + a.1, by omega⟩ : Fin 8) ≠ ⟨4 + b.1, by omega⟩ :=
  fun h => by have := congrArg Fin.val h; dsimp only at this; omega
private lemma fin8_0_ne_1add (a : Fin 3) : (0 : Fin 8) ≠ ⟨1 + a.1, by omega⟩ :=
  fun h => by have := congrArg Fin.val h; dsimp only at this; omega
private lemma fin8_0_ne_4add (a : Fin 3) : (0 : Fin 8) ≠ ⟨4 + a.1, by omega⟩ :=
  fun h => by have := congrArg Fin.val h; dsimp only at this; omega
private lemma fin8_7_ne_1add (a : Fin 3) : (7 : Fin 8) ≠ ⟨1 + a.1, by omega⟩ :=
  fun h => by have := congrArg Fin.val h; dsimp only at this; omega
private lemma fin8_7_ne_4add (a : Fin 3) : (7 : Fin 8) ≠ ⟨4 + a.1, by omega⟩ :=
  fun h => by have := congrArg Fin.val h; dsimp only at this; omega
private lemma fin3_1add_lt8 (a : Fin 3) : 1 + a.1 < 8 := by omega
private lemma fin3_4add_lt8 (a : Fin 3) : 4 + a.1 < 8 := by omega
private lemma fin8_0_ne_7 : (0 : Fin 8) ≠ 7 := by decide
private lemma bool_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by cases b <;> cases h; rfl
private lemma bool_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by cases b <;> cases h; rfl

/- Part 5: Case C (`hnodisj`, `k4 = 0`, `|P| <= 2`). -/
set_option maxHeartbeats 400000 in
private lemma caseC_solve {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (h12 : (mkL3 L).card ≤ 12)
    (hnodisj : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty)
    (hP_le2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card ≤ 2)
    (hk4_0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0)
    (hdeg_le4 : ∀ v : Fin 13, mkD4 L v ≤ 4)
    (hdeg_id : 3 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card +
      (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card +
      (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 4)
    (hrc : ∀ (S : Finset Block13) (R C : Block13 → Block13 → Prop),
      (∀ u v, R u v → R v u) → (∀ u v, C u v → C v u) → S.card ≤ 5 →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C b c → R c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → C a b → R b c → C c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C a b → R b c → C b c → False) →
      RCBicol S R C)
    (hrc_forced : ∀ (S : Finset Block13) (R C : Block13 → Block13 → Prop),
      (∀ u v, R u v → R v u) → (∀ u v, C u v → C v u) → S.card ≤ 4 →
      ∀ t1 ∈ S,
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C b c → R c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → C a b → R b c → C c a → False) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → R a b → C a b → R b c → C b c → False) →
      ∃ b : Block13 → Bool, b t1 = false ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → ¬ (b u = false ∧ b v = false)) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v → ¬ (b u = true ∧ b v = true))) :
    ∃ col : Block13 → Fin 8,
      ∀ a ∈ mkL3 L, ∀ b ∈ mkL3 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
  classical
  have hL3_part : mkL3 L = mkL4 L ∪ mkT3 L := by
    ext b; simp only [mkL3, mkL4, mkT3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, h3⟩; have h4 := hb4 b hbL; by_cases h : b.card = 4
      · exact Or.inl ⟨hbL, h⟩
      · exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj43 : Disjoint (mkL4 L) (mkT3 L) := Finset.disjoint_left.mpr fun b h4 h3 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hT3_le5 : (mkT3 L).card ≤ 5 := by
    rw [hL3_part, card_union_of_disjoint hdisj43, hn4] at h12; omega
  -- Step 1: n0 = 1, n1 = 1, every v has mkD4 L v <= 3
  have hd4_le3 : ∀ v : Fin 13, mkD4 L v ≤ 3 := fun v => by
    have h4 := hdeg_le4 v
    by_contra hgt
    have heq4 : mkD4 L v = 4 := by omega
    have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card :=
      Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, heq4⟩⟩; omega
  have hP_split : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card =
      (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card +
      (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card := by
    have hu : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) =
        (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0) ∪
        (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    rw [hu, card_union_of_disjoint (Finset.disjoint_left.mpr fun v h0 h1 => by
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega)]
  have hn0_1 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card = 1 := by omega
  have hn1_1 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card = 1 := by omega
  obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hn0_1
  obtain ⟨v1, hv1_eq⟩ := Finset.card_eq_one.mp hn1_1
  have hv0_d : mkD4 L v0 = 0 := (mem_filter.mp (show v0 ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v = 0) from hv0_eq.symm ▸ mem_singleton_self v0)).2
  have hv1_d : mkD4 L v1 = 1 := (mem_filter.mp (show v1 ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v = 1) from hv1_eq.symm ▸ mem_singleton_self v1)).2
  have hv01 : v0 ≠ v1 := fun h => by rw [h, hv1_d] at hv0_d; omega
  have hd4_ge2 : ∀ v : Fin 13, v ≠ v0 → v ≠ v1 → 2 ≤ mkD4 L v := fun v h0 h1 => by
    by_contra hlt
    have h01 : mkD4 L v = 0 ∨ mkD4 L v = 1 := by omega
    rcases h01 with h | h
    · exact h0 (mem_singleton.mp (hv0_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩))
    · exact h1 (mem_singleton.mp (hv1_eq ▸ mem_filter.mpr ⟨mem_univ v, h⟩))
  have hv0_nL4 : ∀ b ∈ mkL4 L, v0 ∉ b := fun b hb hv0b => by
    have hpos : 0 < mkD4 L v0 := Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hv0b⟩⟩
    omega
  -- Unique block B0 containing v1
  have hB0_c1 : ((mkL4 L).filter fun b => v1 ∈ b).card = 1 := by
    have heq : (mkL4 L).filter (fun b => v1 ∈ b) = L.filter fun b => b.card = 4 ∧ v1 ∈ b := by
      ext b; simp [mkL4, and_assoc]
    rw [heq]; exact hv1_d
  obtain ⟨B0, hB0_eq⟩ := Finset.card_eq_one.mp hB0_c1
  have hB0_in : B0 ∈ (mkL4 L).filter fun b => v1 ∈ b := hB0_eq.symm ▸ mem_singleton_self B0
  have hB0_L4 : B0 ∈ mkL4 L := (mem_filter.mp hB0_in).1
  have hv1_B0 : v1 ∈ B0 := (mem_filter.mp hB0_in).2
  let B6 := (mkL4 L).erase B0
  have hB6c : B6.card = 6 := by rw [card_erase_of_mem hB0_L4, hn4]
  have hv1_nB6 : ∀ b ∈ B6, v1 ∉ b := fun b hb hv1b =>
    (mem_erase.mp hb).1 (mem_singleton.mp (hB0_eq ▸ mem_filter.mpr ⟨(mem_erase.mp hb).2, hv1b⟩))
  -- B0.erase v1 has card 3 -> enumerate as u : Fin 3 → Fin 13
  have hB0_er3 : (B0.erase v1).card = 3 := by rw [card_erase_of_mem hv1_B0, (mem_filter.mp hB0_L4).2]
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hu_eq⟩ := Finset.card_eq_three.mp hB0_er3
  obtain ⟨u, hu_mem, hu_inj⟩ : ∃ u : Fin 3 → Fin 13, (∀ k, u k ∈ B0.erase v1) ∧ Function.Injective u :=
    ⟨fun k => match k with | 0 => u0 | 1 => u1 | 2 => u2,
     fun k => by fin_cases k <;> rw [hu_eq] <;> simp,
     fun i j h => by fin_cases i <;> fin_cases j <;> dsimp only at h <;> first | rfl | exact absurd h hu01 | exact absurd h hu02 | exact absurd h hu12 | exact absurd h.symm hu01 | exact absurd h.symm hu02 | exact absurd h.symm hu12⟩
  have hu_B0 : ∀ k : Fin 3, u k ∈ B0 := fun k => (mem_erase.mp (hu_mem k)).2
  have hu_nev1 : ∀ k : Fin 3, u k ≠ v1 := fun k => (mem_erase.mp (hu_mem k)).1
  have hu_nev0 : ∀ k : Fin 3, u k ≠ v0 := fun k h => hv0_nL4 B0 hB0_L4 (h ▸ hu_B0 k)
  have hB0_im : B0.erase v1 = Finset.univ.image u := (eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun k _ => hu_mem k)
    (by rw [card_image_of_injective _ hu_inj, card_univ, Fintype.card_fin, hB0_er3])).symm
  -- Every b ∈ B6 hits B0.erase v1 in a unique u k, and each u k has deg 2 in B6 (deg 3 in L4)!
  have hB6_u_le2 : ∀ k : Fin 3, (B6.filter fun b => u k ∈ b).card ≤ 2 := fun k => by
    have hsub : insert B0 (B6.filter fun b => u k ∈ b) ⊆ L.filter fun b => b.card = 4 ∧ u k ∈ b := by
      intro b hb; rcases mem_insert.mp hb with rfl | hbF
      · exact mem_filter.mpr ⟨(mem_filter.mp hB0_L4).1, (mem_filter.mp hB0_L4).2, hu_B0 k⟩
      · obtain ⟨hb6, hukb⟩ := mem_filter.mp hbF
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hb6).2).1, (mem_filter.mp (mem_erase.mp hb6).2).2, hukb⟩
    have hB0n : B0 ∉ B6.filter fun b => u k ∈ b := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hle := card_le_card hsub; rw [card_insert_of_notMem hB0n] at hle
    have h3 := hd4_le3 (u k); change (B6.filter fun b => u k ∈ b).card + 1 ≤ mkD4 L (u k) at hle; omega
  have hB6_cov_u : B6 = (Finset.univ : Finset (Fin 3)).biUnion fun k => B6.filter fun b => u k ∈ b := by
    ext b; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · intro hb6
      obtain ⟨z, hz⟩ := hnodisj b (mem_erase.mp hb6).2 B0 hB0_L4
      obtain ⟨hzb, hzB0⟩ := mem_inter.mp hz
      have hzv1 : z ≠ v1 := fun h => hv1_nB6 b hb6 (h ▸ hzb)
      obtain ⟨k, _, rfl⟩ := mem_image.mp (hB0_im ▸ mem_erase.mpr ⟨hzv1, hzB0⟩)
      exact ⟨k, hb6, hzb⟩
    · rintro ⟨_, hb6, _⟩; exact hb6
  have hB6_disj_u : ∀ i j : Fin 3, i ≠ j → Disjoint (B6.filter fun b => u i ∈ b) (B6.filter fun b => u j ∈ b) := by
    intro i j hij; rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨hb6, hui⟩ := mem_filter.mp hb1; obtain ⟨_, huj⟩ := mem_filter.mp hb2
    have hsub : ({u i, u j} : Block13) ⊆ b ∩ B0 :=
      insert_subset (mem_inter.mpr ⟨hui, hu_B0 i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huj, hu_B0 j⟩))
    have := card_le_card hsub; rw [card_pair (fun h => hij (hu_inj h))] at this
    have := hlin b (mem_filter.mp (mem_erase.mp hb6).2).1 B0 (mem_filter.mp hB0_L4).1 (mem_erase.mp hb6).1; omega
  have hB6_u_eq2 : ∀ k : Fin 3, (B6.filter fun b => u k ∈ b).card = 2 := by
    have hsum6 : ∑ k : Fin 3, (B6.filter fun b => u k ∈ b).card = 6 := by
      rw [← card_biUnion (fun i _ j _ hij => hB6_disj_u i j hij), ← hB6_cov_u, hB6c]
    have h0 := hB6_u_le2 0; have h1 := hB6_u_le2 1; have h2 := hB6_u_le2 2
    rw [Fin.sum_univ_three] at hsum6
    intro k; fin_cases k
    · change (B6.filter fun b => u 0 ∈ b).card = 2; omega
    · change (B6.filter fun b => u 1 ∈ b).card = 2; omega
    · change (B6.filter fun b => u 2 ∈ b).card = 2; omega
  have hu_d3 : ∀ k : Fin 3, mkD4 L (u k) = 3 := fun k => by
    have hsub : L.filter (fun b => b.card = 4 ∧ u k ∈ b) = insert B0 (B6.filter fun b => u k ∈ b) := by
      ext b; simp only [mem_filter, mem_insert, B6, mem_erase, mkL4]
      constructor
      · rintro ⟨hbL, hb4', hukb⟩
        by_cases h : b = B0; exact Or.inl h; exact Or.inr ⟨⟨h, hbL, hb4'⟩, hukb⟩
      · rintro (rfl | ⟨⟨_, hbL, hb4'⟩, hukb⟩)
        · exact ⟨(mem_filter.mp hB0_L4).1, (mem_filter.mp hB0_L4).2, hu_B0 k⟩
        · exact ⟨hbL, hb4', hukb⟩
    have hB0n : B0 ∉ B6.filter fun b => u k ∈ b := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    change (L.filter fun b => b.card = 4 ∧ u k ∈ b).card = 3
    rw [hsub, card_insert_of_notMem hB0n, hB6_u_eq2 k]
  -- W = univ \ insert v0 B0 has card 8, sum of mkD4 over W = 18, so 2 vertices wa ≠ wb have d4 = 3!
  let W : Block13 := Finset.univ \ insert v0 B0
  have hWc : W.card = 8 := by
    have h5 : (insert v0 B0).card = 5 := by
      rw [card_insert_of_notMem (hv0_nL4 B0 hB0_L4), (mem_filter.mp hB0_L4).2]
    have hsp := card_sdiff_add_card_inter (Finset.univ : Block13) (insert v0 B0)
    rw [Finset.inter_eq_right.mpr (subset_univ _), card_univ, Fintype.card_fin, h5] at hsp; exact Nat.add_right_cancel (by omega : W.card + 5 = 8 + 5)
  have hsum28 : ∑ v : Fin 13, mkD4 L v = 28 := by
    have hswap : ∑ v : Fin 13, mkD4 L v = ∑ b ∈ mkL4 L, b.card := by
      calc ∑ v : Fin 13, mkD4 L v
          = ∑ v : Fin 13, ∑ b ∈ mkL4 L, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by
              rw [sum_boole, Nat.cast_id]; simp only [mkD4]; congr 1; ext b; simp [mkL4, mem_filter, and_assoc]
        _ = ∑ b ∈ mkL4 L, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
        _ = ∑ b ∈ mkL4 L, b.card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp
    rw [hswap, sum_congr rfl fun b hb => (mem_filter.mp hb).2, sum_const, smul_eq_mul, hn4]
  have hsumW : ∑ v ∈ W, mkD4 L v = 18 := by
    have hpart : (Finset.univ : Block13) = W ∪ insert v0 B0 := by
      ext v; simp only [W, mem_univ, mem_union, mem_sdiff, true_and, true_iff]
      by_cases hv : v ∈ insert v0 B0
      · exact Or.inr hv
      · exact Or.inl hv
    have hdisj : Disjoint W (insert v0 B0) := disjoint_sdiff_self_left
    have hsumB0 : ∑ v ∈ insert v0 B0, mkD4 L v = 10 := by
      rw [sum_insert (hv0_nL4 B0 hB0_L4), hv0_d, zero_add, ← insert_erase hv1_B0,
          sum_insert (notMem_erase v1 B0), hv1_d, hB0_im, sum_image (fun i _ j _ h => hu_inj h)]
      rw [sum_congr rfl fun k _ => hu_d3 k, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    have h28 : ∑ v ∈ W, mkD4 L v + ∑ v ∈ insert v0 B0, mkD4 L v = 28 := by
      rw [← sum_union hdisj, ← hpart]; exact hsum28
    omega
  have hW_d23 : ∀ v ∈ W, mkD4 L v = 2 ∨ mkD4 L v = 3 := fun v hv => by
    have hnv : v ∉ insert v0 B0 := (mem_sdiff.mp hv).2
    have hne0 : v ≠ v0 := fun h => hnv (h ▸ mem_insert_self v0 B0)
    have hne1 : v ≠ v1 := fun h => hnv (h ▸ mem_insert_of_mem hv1_B0)
    have hge := hd4_ge2 v hne0 hne1; have hle := hd4_le3 v; omega
  let W3 := W.filter fun v => mkD4 L v = 3
  have hW3c : W3.card = 2 := by
    have hsum_split : ∑ v ∈ W, mkD4 L v = 2 * W.card + W3.card := by
      have hpt : ∀ v ∈ W, mkD4 L v = 2 + if mkD4 L v = 3 then 1 else 0 := fun v hv => by
        rcases hW_d23 v hv with h | h <;> simp [h]
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
    omega
  obtain ⟨wa, wb, hwab, hW3_eq⟩ := Finset.card_eq_two.mp hW3c
  have hwa3 : wa ∈ W3 := by rw [hW3_eq]; simp
  have hwb3 : wb ∈ W3 := by rw [hW3_eq]; simp
  have hwaW : wa ∈ W := (mem_filter.mp hwa3).1
  have hwbW : wb ∈ W := (mem_filter.mp hwb3).1
  have hwa_d : mkD4 L wa = 3 := (mem_filter.mp hwa3).2
  have hwb_d : mkD4 L wb = 3 := (mem_filter.mp hwb3).2
  have hwa_nB0 : wa ∉ B0 := fun h => (mem_sdiff.mp hwaW).2 (mem_insert_of_mem h)
  have hwb_nB0 : wb ∉ B0 := fun h => (mem_sdiff.mp hwbW).2 (mem_insert_of_mem h)
  have hwa_nv0 : wa ≠ v0 := fun h => (mem_sdiff.mp hwaW).2 (h ▸ mem_insert_self v0 B0)
  have hwb_nv0 : wb ≠ v0 := fun h => (mem_sdiff.mp hwbW).2 (h ▸ mem_insert_self v0 B0)
  -- Key lemma: NO block b ∈ B6 contains BOTH wa and wb!
  have hno_wab : ∀ b ∈ B6, ¬ (wa ∈ b ∧ wb ∈ b) := by
    intro b hb6 ⟨hwab1, hwab2⟩
    obtain ⟨k, _, hkb⟩ := mem_biUnion.mp (hB6_cov_u ▸ hb6)
    have hukb : u k ∈ b := (mem_filter.mp hkb).2
    have hne_ua : u k ≠ wa := fun h => hwa_nB0 (h ▸ hu_B0 k)
    have hne_ub : u k ≠ wb := fun h => hwb_nB0 (h ▸ hu_B0 k)
    have h1 : (((b.erase (u k)).erase wa).erase wb).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hwab.symm, mem_erase.mpr ⟨hne_ub.symm, hwab2⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hne_ua.symm, hwab1⟩),
          card_erase_of_mem hukb, (mem_filter.mp (mem_erase.mp hb6).2).2]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
    have hzE : z ∈ ((b.erase (u k)).erase wa).erase wb := hz_eq.symm ▸ mem_singleton_self z
    have hzb : z ∈ b := (mem_erase.mp (mem_erase.mp (mem_erase.mp hzE).2).2).2
    have hz_ne_u : z ≠ u k := (mem_erase.mp (mem_erase.mp (mem_erase.mp hzE).2).2).1
    have hz_ne_a : z ≠ wa := (mem_erase.mp (mem_erase.mp hzE).2).1
    have hz_ne_b : z ≠ wb := (mem_erase.mp hzE).1
    have hzv0 : z ≠ v0 := fun h => hv0_nL4 b (mem_erase.mp hb6).2 (h ▸ hzb)
    have hzv1 : z ≠ v1 := fun h => hv1_nB6 b hb6 (h ▸ hzb)
    have hzd2 : 2 ≤ mkD4 L z := hd4_ge2 z hzv0 hzv1
    -- In B6.erase b (card 5), the 4 disjoint neighbor sets of u k, wa, wb, z have cards >= 1, 2, 2, 1 (sum >= 6)!
    have hdeg_in : ∀ x ∈ b, x ∉ B0 → (B6.erase b |>.filter fun d => x ∈ d).card = mkD4 L x - 1 := fun x hxb hxnB0 => by
      have heq : insert b ((B6.erase b).filter fun d => x ∈ d) = L.filter fun d => d.card = 4 ∧ x ∈ d := by
        ext d; simp only [mem_insert, mem_filter, mem_erase, B6, mkL4]
        constructor
        · rintro (rfl | ⟨⟨_, _, hdL, hd4⟩, hxd⟩)
          · exact ⟨(mem_filter.mp (mem_erase.mp hb6).2).1, (mem_filter.mp (mem_erase.mp hb6).2).2, hxb⟩
          · exact ⟨hdL, hd4, hxd⟩
        · rintro ⟨hdL, hd4, hxd⟩
          by_cases hdb : d = b; exact Or.inl hdb
          exact Or.inr ⟨⟨hdb, fun h => hxnB0 (h ▸ hxd), hdL, hd4⟩, hxd⟩
      have hbn : b ∉ (B6.erase b).filter fun d => x ∈ d := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hcard := congrArg Finset.card heq; rw [card_insert_of_notMem hbn] at hcard
      change ((B6.erase b).filter fun d => x ∈ d).card + 1 = mkD4 L x at hcard; omega
    have hznB0 : z ∉ B0 := fun hzB0 => by
      have hsub : ({u k, z} : Block13) ⊆ b ∩ B0 := insert_subset (mem_inter.mpr ⟨hukb, hu_B0 k⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzb, hzB0⟩))
      have := card_le_card hsub; rw [card_pair hz_ne_u.symm] at this
      have := hlin b (mem_filter.mp (mem_erase.mp hb6).2).1 B0 (mem_filter.mp hB0_L4).1 (mem_erase.mp hb6).1; omega
    let Su := (B6.erase b).filter fun d => u k ∈ d
    let Sa := (B6.erase b).filter fun d => wa ∈ d
    let Sb := (B6.erase b).filter fun d => wb ∈ d
    let Sz := (B6.erase b).filter fun d => z ∈ d
    have hSuc : Su.card = 1 := by
      have heq : Su = (B6.filter fun d => u k ∈ d).erase b := by
        ext d; simp only [Su, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb6, hukb⟩), hB6_u_eq2 k]
    have hSac : Sa.card = 2 := by rw [hdeg_in wa hwab1 hwa_nB0, hwa_d]
    have hSbc : Sb.card = 2 := by rw [hdeg_in wb hwab2 hwb_nB0, hwb_d]
    have hSzc : 1 ≤ Sz.card := by rw [hdeg_in z hzb hznB0]; omega
    have hdisj_xy : ∀ x y : Fin 13, x ∈ b → y ∈ b → x ≠ y →
        Disjoint ((B6.erase b).filter fun d => x ∈ d) ((B6.erase b).filter fun d => y ∈ d) := fun x y hxb hyb hxy =>
      Finset.disjoint_left.mpr fun d hd1 hd2 => by
        obtain ⟨hdE, hxd⟩ := mem_filter.mp hd1; obtain ⟨_, hyd⟩ := mem_filter.mp hd2
        have hsub : ({x, y} : Block13) ⊆ d ∩ b := insert_subset (mem_inter.mpr ⟨hxd, hxb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyd, hyb⟩))
        have := card_le_card hsub; rw [card_pair hxy] at this
        have := hlin d (mem_filter.mp (mem_erase.mp (mem_erase.mp hdE).2).2).1 b (mem_filter.mp (mem_erase.mp hb6).2).1 (mem_erase.mp hdE).1; omega
    have hsub5 : Su ∪ Sa ∪ Sb ∪ Sz ⊆ B6.erase b :=
      union_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)) (filter_subset _ _)
    have hle5 := card_le_card hsub5
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_xy (u k) z hukb hzb hz_ne_u.symm, hdisj_xy wa z hwab1 hzb hz_ne_a.symm⟩, hdisj_xy wb z hwab2 hzb hz_ne_b.symm⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_xy (u k) wb hukb hwab2 hne_ub, hdisj_xy wa wb hwab1 hwab2 hwab⟩),
        card_union_of_disjoint (hdisj_xy (u k) wa hukb hwab1 hne_ua),
        card_erase_of_mem hb6, hB6c] at hle5
    change Su.card + Sa.card + Sb.card + Sz.card ≤ 5 at hle5
    omega
  -- Therefore Rs = B6.filter (wa ∈ ·) (card 3) and Cs = B6.filter (wb ∈ ·) (card 3) partition B6!
  let Rs := B6.filter fun b => wa ∈ b
  let Cs := B6.filter fun b => wb ∈ b
  have hRsc : Rs.card = 3 := by
    have heq : Rs = L.filter fun b => b.card = 4 ∧ wa ∈ b := by
      ext b; simp only [Rs, B6, mkL4, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨fun h => hwa_nB0 (h ▸ h3), h1, h2⟩, h3⟩⟩
    rw [heq]; exact hwa_d
  have hCsc : Cs.card = 3 := by
    have heq : Cs = L.filter fun b => b.card = 4 ∧ wb ∈ b := by
      ext b; simp only [Cs, B6, mkL4, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨fun h => hwb_nB0 (h ▸ h3), h1, h2⟩, h3⟩⟩
    rw [heq]; exact hwb_d
  have hdisj_RC : Disjoint Rs Cs := Finset.disjoint_left.mpr fun b hR hC =>
    hno_wab b (mem_filter.mp hR).1 ⟨(mem_filter.mp hR).2, (mem_filter.mp hC).2⟩
  have hRC_union : Rs ∪ Cs = B6 := eq_of_subset_of_card_le
    (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint hdisj_RC, hRsc, hCsc, hB6c])
  -- For each k : Fin 3, u k is in a unique R k ∈ Rs and a unique C k ∈ Cs!
  have hRC_ex : ∀ k : Fin 3, (∃ b ∈ Rs, u k ∈ b) ∧ (∃ b ∈ Cs, u k ∈ b) := fun k => by
    obtain ⟨b1, b2, hb12, heq⟩ := Finset.card_eq_two.mp (hB6_u_eq2 k)
    have hb1M : b1 ∈ B6.filter fun b => u k ∈ b := by rw [heq]; simp
    have hb2M : b2 ∈ B6.filter fun b => u k ∈ b := by rw [heq]; simp
    obtain ⟨hb1_6, hu1⟩ := mem_filter.mp hb1M; obtain ⟨hb2_6, hu2⟩ := mem_filter.mp hb2M
    have hno_bothR : ¬ (b1 ∈ Rs ∧ b2 ∈ Rs) := fun ⟨h1, h2⟩ => by
      have hsub : ({u k, wa} : Block13) ⊆ b1 ∩ b2 :=
        insert_subset (mem_inter.mpr ⟨hu1, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩))
      have := card_le_card hsub; rw [card_pair (fun h => hwa_nB0 (by rw [← h]; exact hu_B0 k))] at this
      have := hlin b1 (mem_filter.mp (mem_erase.mp hb1_6).2).1 b2 (mem_filter.mp (mem_erase.mp hb2_6).2).1 hb12; omega
    have hno_bothC : ¬ (b1 ∈ Cs ∧ b2 ∈ Cs) := fun ⟨h1, h2⟩ => by
      have hsub : ({u k, wb} : Block13) ⊆ b1 ∩ b2 :=
        insert_subset (mem_inter.mpr ⟨hu1, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩))
      have := card_le_card hsub; rw [card_pair (fun h => hwb_nB0 (by rw [← h]; exact hu_B0 k))] at this
      have := hlin b1 (mem_filter.mp (mem_erase.mp hb1_6).2).1 b2 (mem_filter.mp (mem_erase.mp hb2_6).2).1 hb12; omega
    rcases mem_union.mp (hRC_union.symm ▸ hb1_6) with h1R | h1C <;>
    rcases mem_union.mp (hRC_union.symm ▸ hb2_6) with h2R | h2C
    · exact absurd ⟨h1R, h2R⟩ hno_bothR
    · exact ⟨⟨b1, h1R, hu1⟩, ⟨b2, h2C, hu2⟩⟩
    · exact ⟨⟨b2, h2R, hu2⟩, ⟨b1, h1C, hu1⟩⟩
    · exact absurd ⟨h1C, h2C⟩ hno_bothC
  obtain ⟨R, hR_Rs, hR_u⟩ : ∃ R : Fin 3 → Block13, (∀ k, R k ∈ Rs) ∧ (∀ k, u k ∈ R k) :=
    ⟨fun k => (hRC_ex k).1.choose, fun k => (hRC_ex k).1.choose_spec.1, fun k => (hRC_ex k).1.choose_spec.2⟩
  obtain ⟨C, hC_Cs, hC_u⟩ : ∃ C : Fin 3 → Block13, (∀ k, C k ∈ Cs) ∧ (∀ k, u k ∈ C k) :=
    ⟨fun k => (hRC_ex k).2.choose, fun k => (hRC_ex k).2.choose_spec.1, fun k => (hRC_ex k).2.choose_spec.2⟩
  have hR_B6 : ∀ k, R k ∈ B6 := fun k => (mem_filter.mp (hR_Rs k)).1
  have hC_B6 : ∀ k, C k ∈ B6 := fun k => (mem_filter.mp (hC_Cs k)).1
  have hR_L4 : ∀ k, R k ∈ mkL4 L := fun k => (mem_erase.mp (hR_B6 k)).2
  have hC_L4 : ∀ k, C k ∈ mkL4 L := fun k => (mem_erase.mp (hC_B6 k)).2
  have hR_wa : ∀ k, wa ∈ R k := fun k => (mem_filter.mp (hR_Rs k)).2
  have hC_wb : ∀ k, wb ∈ C k := fun k => (mem_filter.mp (hC_Cs k)).2
  have hR_neB0 : ∀ k, R k ≠ B0 := fun k => (mem_erase.mp (hR_B6 k)).1
  have hC_neB0 : ∀ k, C k ≠ B0 := fun k => (mem_erase.mp (hC_B6 k)).1
  have hR_neC : ∀ i j, R i ≠ C j := fun i j h => Finset.disjoint_left.mp hdisj_RC (hR_Rs i) (h ▸ hC_Cs j)
  have hR_inj : Function.Injective R := fun i j h => by
    by_contra hij
    have hsub : ({u i, u j} : Block13) ⊆ R i ∩ B0 :=
      insert_subset (mem_inter.mpr ⟨hR_u i, hu_B0 i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hR_u j, hu_B0 j⟩))
    have := card_le_card hsub; rw [card_pair (fun he => hij (hu_inj he))] at this
    have := hlin (R i) (mem_filter.mp (hR_L4 i)).1 B0 (mem_filter.mp hB0_L4).1 (hR_neB0 i); omega
  have hC_inj : Function.Injective C := fun i j h => by
    by_contra hij
    have hsub : ({u i, u j} : Block13) ⊆ C i ∩ B0 :=
      insert_subset (mem_inter.mpr ⟨hC_u i, hu_B0 i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hC_u j, hu_B0 j⟩))
    have := card_le_card hsub; rw [card_pair (fun he => hij (hu_inj he))] at this
    have := hlin (C i) (mem_filter.mp (hC_L4 i)).1 B0 (mem_filter.mp hB0_L4).1 (hC_neB0 i); omega
  have hL4_cases : ∀ b ∈ mkL4 L, b = B0 ∨ (∃ i : Fin 3, b = R i) ∨ (∃ j : Fin 3, b = C j) := fun b hb => by
    have hRs_im : Rs = Finset.univ.image R := (eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ => hR_Rs k)
      (by rw [card_image_of_injective _ hR_inj, card_univ, Fintype.card_fin, hRsc])).symm
    have hCs_im : Cs = Finset.univ.image C := (eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ => hC_Cs k)
      (by rw [card_image_of_injective _ hC_inj, card_univ, Fintype.card_fin, hCsc])).symm
    by_cases hB : b = B0
    · exact Or.inl hB
    · have hb6 : b ∈ B6 := mem_erase.mpr ⟨hB, hb⟩
      rcases mem_union.mp (hRC_union.symm ▸ hb6) with hR | hC
      · obtain ⟨i, _, rfl⟩ := mem_image.mp (hRs_im ▸ hR); exact Or.inr (Or.inl ⟨i, rfl⟩)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp (hCs_im ▸ hC); exact Or.inr (Or.inr ⟨j, rfl⟩)
  -- Unified 3x3 grid: g i j ∈ R i ∩ C j, with g k k = u k!
  obtain ⟨g, hgR, hgC, hg_diag⟩ : ∃ g : Fin 3 → Fin 3 → Fin 13,
      (∀ i j, g i j ∈ R i) ∧ (∀ i j, g i j ∈ C j) ∧ (∀ k, g k k = u k) :=
    ⟨fun i j => if i = j then u i else (hnodisj (R i) (hR_L4 i) (C j) (hC_L4 j)).choose,
     fun i j => by dsimp only; split_ifs with h; exact hR_u i; exact (mem_inter.mp (hnodisj (R i) (hR_L4 i) (C j) (hC_L4 j)).choose_spec).1,
     fun i j => by dsimp only; split_ifs with h; subst h; exact hC_u i; exact (mem_inter.mp (hnodisj (R i) (hR_L4 i) (C j) (hC_L4 j)).choose_spec).2,
     fun k => by dsimp only; rw [if_pos rfl]⟩
  have hR_nwb : ∀ i : Fin 3, wb ∉ R i := fun i h => hno_wab (R i) (hR_B6 i) ⟨hR_wa i, h⟩
  have hC_nwa : ∀ j : Fin 3, wa ∉ C j := fun j h => hno_wab (C j) (hC_B6 j) ⟨h, hC_wb j⟩
  have hg_n4 : ∀ i j : Fin 3, g i j ≠ v0 ∧ g i j ≠ v1 ∧ g i j ≠ wa ∧ g i j ≠ wb := fun i j =>
    ⟨fun h => hv0_nL4 (R i) (hR_L4 i) (h ▸ hgR i j),
     fun h => hv1_nB6 (R i) (hR_B6 i) (h ▸ hgR i j),
     fun h => hC_nwa j (h ▸ hgC i j),
     fun h => hR_nwb i (h ▸ hgR i j)⟩
  have hg_inj2 : ∀ i1 j1 i2 j2 : Fin 3, g i1 j1 = g i2 j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 heq
    have hi : i1 = i2 := by
      by_contra hne
      have hsub : ({wa, g i1 j1} : Block13) ⊆ R i1 ∩ R i2 :=
        insert_subset (mem_inter.mpr ⟨hR_wa i1, hR_wa i2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgR i1 j1, heq ▸ hgR i2 j2⟩))
      have := card_le_card hsub; rw [card_pair (hg_n4 i1 j1).2.2.1.symm] at this
      have := hlin (R i1) (mem_filter.mp (hR_L4 i1)).1 (R i2) (mem_filter.mp (hR_L4 i2)).1 (fun h => hne (hR_inj h)); omega
    have hj : j1 = j2 := by
      by_contra hne
      have hsub : ({wb, g i1 j1} : Block13) ⊆ C j1 ∩ C j2 :=
        insert_subset (mem_inter.mpr ⟨hC_wb j1, hC_wb j2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgC i1 j1, heq ▸ hgC i2 j2⟩))
      have := card_le_card hsub; rw [card_pair (hg_n4 i1 j1).2.2.2.symm] at this
      have := hlin (C j1) (mem_filter.mp (hC_L4 j1)).1 (C j2) (mem_filter.mp (hC_L4 j2)).1 (fun h => hne (hC_inj h)); omega
    exact ⟨hi, hj⟩
  have hg_inj : Function.Injective (fun p : Fin 3 × Fin 3 => g p.1 p.2) := fun ⟨i1, j1⟩ ⟨i2, j2⟩ h =>
    Prod.ext (hg_inj2 i1 j1 i2 j2 h).1 (hg_inj2 i1 j1 i2 j2 h).2
  let S4 : Block13 := {v0, v1, wa, wb}
  let Grid : Block13 := Finset.univ.image (fun p : Fin 3 × Fin 3 => g p.1 p.2)
  have hS4c : S4.card = 4 := by
    have h1a : v1 ≠ wa := fun h => hwa_nB0 (h ▸ hv1_B0)
    have h1b : v1 ≠ wb := fun h => hwb_nB0 (h ▸ hv1_B0)
    simp only [S4]
    rw [card_insert_of_notMem (by simp [hv01, hwa_nv0.symm, hwb_nv0.symm]),
        card_insert_of_notMem (by simp [h1a, h1b]), card_pair hwab]
  have hGridc : Grid.card = 9 := by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_prod, Fintype.card_fin]
  have hdisj_SG : Disjoint S4 Grid := Finset.disjoint_left.mpr fun x hxS hxG => by
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hxG
    simp only [S4, mem_insert, mem_singleton] at hxS
    rcases hxS with h|h|h|h
    · exact (hg_n4 i j).1 h
    · exact (hg_n4 i j).2.1 h
    · exact (hg_n4 i j).2.2.1 h
    · exact (hg_n4 i j).2.2.2 h
  have hSG_univ : S4 ∪ Grid = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_union_of_disjoint hdisj_SG, hS4c, hGridc, Fintype.card_fin])
  have h01_3 : (0 : Fin 3) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  have h02_3 : (0 : Fin 3) ≠ 2 := by intro h; have := congrArg Fin.val h; simp at this
  have h12_3 : (1 : Fin 3) ≠ 2 := by intro h; have := congrArg Fin.val h; simp at this
  have hB0_grid : B0 = {v1, g 0 0, g 1 1, g 2 2} := by
    have hsub : ({v1, g 0 0, g 1 1, g 2 2} : Block13) ⊆ B0 :=
      insert_subset hv1_B0 (insert_subset (hg_diag 0 ▸ hu_B0 0) (insert_subset (hg_diag 1 ▸ hu_B0 1) (singleton_subset_iff.mpr (hg_diag 2 ▸ hu_B0 2))))
    have h01 : g 0 0 ≠ g 1 1 := fun h => h01_3 (hg_inj2 0 0 1 1 h).1
    have h02 : g 0 0 ≠ g 2 2 := fun h => h02_3 (hg_inj2 0 0 2 2 h).1
    have h12 : g 1 1 ≠ g 2 2 := fun h => h12_3 (hg_inj2 1 1 2 2 h).1
    have hc4 : ({v1, g 0 0, g 1 1, g 2 2} : Block13).card = 4 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h|h); exact (hg_n4 0 0).2.1 h.symm; exact (hg_n4 1 1).2.1 h.symm; exact (hg_n4 2 2).2.1 h.symm),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact h01 h; exact h02 h), card_pair h12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc4, (mem_filter.mp hB0_L4).2])).symm
  have hR_eq : ∀ i : Fin 3, R i = {wa, g i 0, g i 1, g i 2} := fun i => by
    have hsub : ({wa, g i 0, g i 1, g i 2} : Block13) ⊆ R i :=
      insert_subset (hR_wa i) (insert_subset (hgR i 0) (insert_subset (hgR i 1) (singleton_subset_iff.mpr (hgR i 2))))
    have h01 : g i 0 ≠ g i 1 := fun h => h01_3 (hg_inj2 i 0 i 1 h).2
    have h02 : g i 0 ≠ g i 2 := fun h => h02_3 (hg_inj2 i 0 i 2 h).2
    have h12 : g i 1 ≠ g i 2 := fun h => h12_3 (hg_inj2 i 1 i 2 h).2
    have hc4 : ({wa, g i 0, g i 1, g i 2} : Block13).card = 4 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h|h); exact (hg_n4 i 0).2.2.1 h.symm; exact (hg_n4 i 1).2.2.1 h.symm; exact (hg_n4 i 2).2.2.1 h.symm),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact h01 h; exact h02 h), card_pair h12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc4, (mem_filter.mp (hR_L4 i)).2])).symm
  have hC_eq : ∀ j : Fin 3, C j = {wb, g 0 j, g 1 j, g 2 j} := fun j => by
    have hsub : ({wb, g 0 j, g 1 j, g 2 j} : Block13) ⊆ C j :=
      insert_subset (hC_wb j) (insert_subset (hgC 0 j) (insert_subset (hgC 1 j) (singleton_subset_iff.mpr (hgC 2 j))))
    have h01 : g 0 j ≠ g 1 j := fun h => h01_3 (hg_inj2 0 j 1 j h).1
    have h02 : g 0 j ≠ g 2 j := fun h => h02_3 (hg_inj2 0 j 2 j h).1
    have h12 : g 1 j ≠ g 2 j := fun h => h12_3 (hg_inj2 1 j 2 j h).1
    have hc4 : ({wb, g 0 j, g 1 j, g 2 j} : Block13).card = 4 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h|h); exact (hg_n4 0 j).2.2.2 h.symm; exact (hg_n4 1 j).2.2.2 h.symm; exact (hg_n4 2 j).2.2.2 h.symm),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact h01 h; exact h02 h), card_pair h12]
    exact (eq_of_subset_of_card_le hsub (by rw [hc4, (mem_filter.mp (hC_L4 j)).2])).symm
  have hT3_le1_L4 : ∀ t ∈ mkT3 L, ∀ b ∈ mkL4 L, (t ∩ b).card ≤ 1 := fun t ht b hb =>
    hlin t (mem_filter.mp ht).1 b (mem_filter.mp hb).1
      (fun h => by subst h; have h3 := (mem_filter.mp ht).2; have h4 := (mem_filter.mp hb).2; omega)
  have hT3_g_diff : ∀ t ∈ mkT3 L, ∀ i1 j1 i2 j2 : Fin 3, g i1 j1 ∈ t → g i2 j2 ∈ t → (i1, j1) ≠ (i2, j2) → i1 ≠ i2 ∧ j1 ≠ j2 := by
    intro t ht i1 j1 i2 j2 h1 h2 hne
    have hne_g : g i1 j1 ≠ g i2 j2 := fun h => hne (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    refine ⟨fun hi => ?_, fun hj => ?_⟩
    · subst hi
      have hsub : ({g i1 j1, g i1 j2} : Block13) ⊆ t ∩ R i1 := insert_subset (mem_inter.mpr ⟨h1, hgR i1 j1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hgR i1 j2⟩))
      have := card_le_card hsub; rw [card_pair hne_g] at this; have := hT3_le1_L4 t ht (R i1) (hR_L4 i1); omega
    · subst hj
      have hsub : ({g i1 j1, g i2 j1} : Block13) ⊆ t ∩ C j1 := insert_subset (mem_inter.mpr ⟨h1, hgC i1 j1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hgC i2 j1⟩))
      have := card_le_card hsub; rw [card_pair hne_g] at this; have := hT3_le1_L4 t ht (C j1) (hC_L4 j1); omega
  -- If wa ∈ t (or wb ∈ t), then t ⊆ S4!
  have hT3_wa_sub : ∀ t ∈ mkT3 L, wa ∈ t → t ⊆ S4 := fun t ht hwat x hxt => by
    rcases mem_union.mp (hSG_univ ▸ mem_univ x) with hxS | hxG
    · exact hxS
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hxG
      have hsub : ({wa, g i j} : Block13) ⊆ t ∩ R i := insert_subset (mem_inter.mpr ⟨hwat, hR_wa i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hgR i j⟩))
      have := card_le_card hsub; rw [card_pair (hg_n4 i j).2.2.1.symm] at this; have := hT3_le1_L4 t ht (R i) (hR_L4 i); omega
  have hT3_wb_sub : ∀ t ∈ mkT3 L, wb ∈ t → t ⊆ S4 := fun t ht hwbt x hxt => by
    rcases mem_union.mp (hSG_univ ▸ mem_univ x) with hxS | hxG
    · exact hxS
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hxG
      have hsub : ({wb, g i j} : Block13) ⊆ t ∩ C j := insert_subset (mem_inter.mpr ⟨hwbt, hC_wb j⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hgC i j⟩))
      have := card_le_card hsub; rw [card_pair (hg_n4 i j).2.2.2.symm] at this; have := hT3_le1_L4 t ht (C j) (hC_L4 j); omega
  -- Define the 4 explicit groups of mkT3 L:
  -- G7 = {v1, wa, wb} and the 3 odd grid triples {g 0 0, g 1 2, g 2 1}, {g 1 1, g 0 2, g 2 0}, {g 2 2, g 0 1, g 1 0}
  -- G0 = {v0, wa, wb} and the 2 derangements {g 0 1, g 1 2, g 2 0}, {g 0 2, g 1 0, g 2 1}
  -- Tstar = {t ∈ mkT3 L | v0 ∈ t ∧ v1 ∈ t} (card <= 1!)
  -- Grc = mkT3 L \ (G7 ∪ G0 ∪ Tstar)
  let G7set : Finset Block13 := {{v1, wa, wb}, {g 0 0, g 1 2, g 2 1}, {g 1 1, g 0 2, g 2 0}, {g 2 2, g 0 1, g 1 0}}
  let G0set : Finset Block13 := {{v0, wa, wb}, {g 0 1, g 1 2, g 2 0}, {g 0 2, g 1 0, g 2 1}}
  let G7 := (mkT3 L).filter fun t => t ∈ G7set
  let G0 := (mkT3 L).filter fun t => t ∈ G0set
  let Tstar := (mkT3 L).filter fun t => v0 ∈ t ∧ v1 ∈ t
  let Grc := (mkT3 L).filter fun t => t ∉ G7set ∧ t ∉ G0set ∧ ¬ (v0 ∈ t ∧ v1 ∈ t)
  -- Helper: pairwise disjointness of grid/S4 triples
  have hdisj_g : ∀ a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3 : Fin 3,
      (a1, b1) ≠ (c1, d1) → (a1, b1) ≠ (c2, d2) → (a1, b1) ≠ (c3, d3) →
      (a2, b2) ≠ (c1, d1) → (a2, b2) ≠ (c2, d2) → (a2, b2) ≠ (c3, d3) →
      (a3, b3) ≠ (c1, d1) → (a3, b3) ≠ (c2, d2) → (a3, b3) ≠ (c3, d3) →
      Disjoint ({g a1 b1, g a2 b2, g a3 b3} : Block13) {g c1 d1, g c2 d2, g c3 d3} := by
    intro a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl|rfl|rfl <;> rcases hz2 with h|h|h
    · exact h1 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h2 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h3 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h4 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h5 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h6 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h7 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h8 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
    · exact h9 (Prod.ext (hg_inj2 _ _ _ _ h).1 (hg_inj2 _ _ _ _ h).2)
  have hdisj_S4_g : ∀ x : Fin 13, x ∈ S4 → ∀ a1 b1 a2 b2 a3 b3 : Fin 3,
      Disjoint ({x, wa, wb} : Block13) {g a1 b1, g a2 b2, g a3 b3} := fun x hx a1 b1 a2 b2 a3 b3 =>
    Finset.disjoint_left.mpr fun z hz1 hz2 => by
      have hzS : z ∈ S4 := by
        simp only [mem_insert, mem_singleton] at hz1
        rcases hz1 with rfl|rfl|rfl; exact hx; simp [S4]; simp [S4]
      have hzG : z ∈ Grid := by
        simp only [mem_insert, mem_singleton] at hz2
        rcases hz2 with rfl|rfl|rfl <;> exact mem_image.mpr ⟨⟨_, _⟩, mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp hdisj_SG hzS hzG
  -- 1. All distinct pairs in G7 are disjoint!
  have hG7_disj : ∀ a ∈ G7, ∀ b ∈ G7, a ≠ b → Disjoint a b := by
    intro a ha b hb hab
    have ha7 : a ∈ G7set := (mem_filter.mp ha).2; have hb7 : b ∈ G7set := (mem_filter.mp hb).2
    simp only [G7set, mem_insert, mem_singleton] at ha7 hb7
    have hv1S : v1 ∈ S4 := by simp [S4]
    rcases ha7 with h1|h1|h1|h1 <;> rcases hb7 with h2|h2|h2|h2
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; exact hdisj_S4_g v1 hv1S 0 0 1 2 2 1
    · rw [h1, h2]; exact hdisj_S4_g v1 hv1S 1 1 0 2 2 0
    · rw [h1, h2]; exact hdisj_S4_g v1 hv1S 2 2 0 1 1 0
    · rw [h1, h2]; exact (hdisj_S4_g v1 hv1S 0 0 1 2 2 1).symm
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · rw [h1, h2]; exact (hdisj_S4_g v1 hv1S 1 1 0 2 2 0).symm
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · rw [h1, h2]; exact (hdisj_S4_g v1 hv1S 2 2 0 1 1 0).symm
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · exact absurd (h1.trans h2.symm) hab
  -- 2. All distinct pairs in G0 are disjoint AND disjoint from B0!
  have hG0_disj : ∀ a ∈ G0, ∀ b ∈ G0, a ≠ b → Disjoint a b := by
    intro a ha b hb hab
    have ha0 : a ∈ G0set := (mem_filter.mp ha).2; have hb0 : b ∈ G0set := (mem_filter.mp hb).2
    simp only [G0set, mem_insert, mem_singleton] at ha0 hb0
    have hv0S : v0 ∈ S4 := by simp [S4]
    rcases ha0 with h1|h1|h1 <;> rcases hb0 with h2|h2|h2
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; exact hdisj_S4_g v0 hv0S 0 1 1 2 2 0
    · rw [h1, h2]; exact hdisj_S4_g v0 hv0S 0 2 1 0 2 1
    · rw [h1, h2]; exact (hdisj_S4_g v0 hv0S 0 1 1 2 2 0).symm
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · rw [h1, h2]; exact (hdisj_S4_g v0 hv0S 0 2 1 0 2 1).symm
    · rw [h1, h2]; apply hdisj_g <;> exact fin3_prod_ne _ _ _ _ rfl
    · exact absurd (h1.trans h2.symm) hab
  have hG0_disj_B0 : ∀ a ∈ G0, Disjoint a B0 := by
    intro a ha
    have ha0 : a ∈ G0set := (mem_filter.mp ha).2
    simp only [G0set, mem_insert, mem_singleton] at ha0
    rw [hB0_grid, Finset.disjoint_left]; intro z hz1 hz2
    simp only [mem_insert, mem_singleton] at hz2
    rcases ha0 with h1|h1|h1
    · rw [h1] at hz1; simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl|rfl|rfl <;> rcases hz2 with h|h|h|h
      · exact hv01 h
      · exact (hg_n4 0 0).1 h.symm
      · exact (hg_n4 1 1).1 h.symm
      · exact (hg_n4 2 2).1 h.symm
      · exact hwa_nB0 (h ▸ hv1_B0)
      · exact (hg_n4 0 0).2.2.1 h.symm
      · exact (hg_n4 1 1).2.2.1 h.symm
      · exact (hg_n4 2 2).2.2.1 h.symm
      · exact hwb_nB0 (h ▸ hv1_B0)
      · exact (hg_n4 0 0).2.2.2 h.symm
      · exact (hg_n4 1 1).2.2.2 h.symm
      · exact (hg_n4 2 2).2.2.2 h.symm
    · rw [h1] at hz1; simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl|rfl|rfl <;> rcases hz2 with h|h|h|h
      · exact (hg_n4 0 1).2.1 h
      · exact h01_3 (hg_inj2 0 1 0 0 h).2.symm
      · exact h01_3 (hg_inj2 0 1 1 1 h).1
      · exact h02_3 (hg_inj2 0 1 2 2 h).1
      · exact (hg_n4 1 2).2.1 h
      · exact h01_3 (hg_inj2 1 2 0 0 h).1.symm
      · exact h12_3 (hg_inj2 1 2 1 1 h).2.symm
      · exact h12_3 (hg_inj2 1 2 2 2 h).1
      · exact (hg_n4 2 0).2.1 h
      · exact h02_3 (hg_inj2 2 0 0 0 h).1.symm
      · exact h12_3 (hg_inj2 2 0 1 1 h).1.symm
      · exact h02_3 (hg_inj2 2 0 2 2 h).2
    · rw [h1] at hz1; simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl|rfl|rfl <;> rcases hz2 with h|h|h|h
      · exact (hg_n4 0 2).2.1 h
      · exact h02_3 (hg_inj2 0 2 0 0 h).2.symm
      · exact h01_3 (hg_inj2 0 2 1 1 h).1
      · exact h02_3 (hg_inj2 0 2 2 2 h).1
      · exact (hg_n4 1 0).2.1 h
      · exact h01_3 (hg_inj2 1 0 0 0 h).1.symm
      · exact h01_3 (hg_inj2 1 0 1 1 h).2
      · exact h12_3 (hg_inj2 1 0 2 2 h).1
      · exact (hg_n4 2 1).2.1 h
      · exact h02_3 (hg_inj2 2 1 0 0 h).1.symm
      · exact h12_3 (hg_inj2 2 1 1 1 h).1.symm
      · exact h12_3 (hg_inj2 2 1 2 2 h).2
  -- 3. Grc structure: every t ∈ Grc has t = {x, g i1 j1, g i2 j2} with x ∈ {v0, v1}, i1 ≠ i2, j1 ≠ j2!
  have hGrc_struct : ∀ t ∈ Grc, ∃ x : Fin 13, (x = v0 ∨ x = v1) ∧ ∃ i1 j1 i2 j2 : Fin 3,
      i1 ≠ i2 ∧ j1 ≠ j2 ∧ t = {x, g i1 j1, g i2 j2} := by
    intro t htG
    obtain ⟨ht, hn7, hn0, hnstar⟩ := mem_filter.mp htG
    have hwa_nt : wa ∉ t := fun hwat => by
      have hsub := hT3_wa_sub t ht hwat
      have hc : (S4 \ t).card = 1 := by
        have hsp := card_sdiff_add_card_inter S4 t
        rw [Finset.inter_eq_right.mpr hsub, hS4c, (mem_filter.mp ht).2] at hsp; omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc
      have hyM : y ∈ S4 \ t := hy_eq.symm ▸ mem_singleton_self y
      have hyS : y ∈ S4 := (mem_sdiff.mp hyM).1
      have ht_er : t = S4.erase y := by
        ext z; simp only [mem_erase]; constructor
        · intro hz; exact ⟨fun h => (mem_sdiff.mp hyM).2 (h ▸ hz), hsub hz⟩
        · rintro ⟨hzy, hzS⟩; by_contra hzt; exact hzy (mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hzS, hzt⟩))
      simp only [S4, mem_insert, mem_singleton] at hyS
      rcases hyS with rfl|rfl|rfl|rfl
      · have hteq : t = {v1, wa, wb} := by
          rw [ht_er]; ext z; simp only [S4, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz0, rfl|rfl|rfl|rfl⟩; exact absurd rfl hz0; simp; simp; simp
          · rintro (rfl|rfl|rfl); exact ⟨hv01.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hwa_nv0, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨hwb_nv0, Or.inr (Or.inr (Or.inr rfl))⟩
        exact hn7 (by rw [hteq]; simp [G7set])
      · have hteq : t = {v0, wa, wb} := by
          rw [ht_er]; ext z; simp only [S4, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz1, rfl|rfl|rfl|rfl⟩; simp; exact absurd rfl hz1; simp; simp
          · rintro (rfl|rfl|rfl); exact ⟨hv01, Or.inl rfl⟩; exact ⟨fun h => hwa_nB0 (h ▸ hv1_B0), Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨fun h => hwb_nB0 (h ▸ hv1_B0), Or.inr (Or.inr (Or.inr rfl))⟩
        exact hn0 (by rw [hteq]; simp [G0set])
      · exact (mem_sdiff.mp hyM).2 hwat
      · exact hnstar ⟨by rw [ht_er]; exact mem_erase.mpr ⟨hwb_nv0.symm, by simp [S4]⟩,
                      by rw [ht_er]; exact mem_erase.mpr ⟨fun h => hwb_nB0 (h.symm ▸ hv1_B0), by simp [S4]⟩⟩
    have hwb_nt : wb ∉ t := fun hwbt => by
      have hsub := hT3_wb_sub t ht hwbt
      have hc : (S4 \ t).card = 1 := by
        have hsp := card_sdiff_add_card_inter S4 t
        rw [Finset.inter_eq_right.mpr hsub, hS4c, (mem_filter.mp ht).2] at hsp; omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc
      have hyM : y ∈ S4 \ t := hy_eq.symm ▸ mem_singleton_self y
      have hyS : y ∈ S4 := (mem_sdiff.mp hyM).1
      have ht_er : t = S4.erase y := by
        ext z; simp only [mem_erase]; constructor
        · intro hz; exact ⟨fun h => (mem_sdiff.mp hyM).2 (h ▸ hz), hsub hz⟩
        · rintro ⟨hzy, hzS⟩; by_contra hzt; exact hzy (mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hzS, hzt⟩))
      simp only [S4, mem_insert, mem_singleton] at hyS
      rcases hyS with rfl|rfl|rfl|rfl
      · have hteq : t = {v1, wa, wb} := by
          rw [ht_er]; ext z; simp only [S4, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz0, rfl|rfl|rfl|rfl⟩; exact absurd rfl hz0; simp; simp; simp
          · rintro (rfl|rfl|rfl); exact ⟨hv01.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hwa_nv0, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨hwb_nv0, Or.inr (Or.inr (Or.inr rfl))⟩
        exact hn7 (by rw [hteq]; simp [G7set])
      · have hteq : t = {v0, wa, wb} := by
          rw [ht_er]; ext z; simp only [S4, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz1, rfl|rfl|rfl|rfl⟩; simp; exact absurd rfl hz1; simp; simp
          · rintro (rfl|rfl|rfl); exact ⟨hv01, Or.inl rfl⟩; exact ⟨fun h => hwa_nB0 (h ▸ hv1_B0), Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨fun h => hwb_nB0 (h ▸ hv1_B0), Or.inr (Or.inr (Or.inr rfl))⟩
        exact hn0 (by rw [hteq]; simp [G0set])
      · exact hnstar ⟨by rw [ht_er]; exact mem_erase.mpr ⟨hwa_nv0.symm, by simp [S4]⟩,
                      by rw [ht_er]; exact mem_erase.mpr ⟨fun h => hwa_nB0 (h.symm ▸ hv1_B0), by simp [S4]⟩⟩
      · exact (mem_sdiff.mp hyM).2 hwbt
    -- Now t ⊆ {v0, v1} ∪ Grid, and ¬(v0 ∈ t ∧ v1 ∈ t), and if neither v0 nor v1 in t then t ⊆ Grid -> t ∈ G7set ∪ G0set!
    have h01_or : v0 ∈ t ∨ v1 ∈ t := by
      by_contra hno; push Not at hno
      have ht_subG : t ⊆ Grid := fun z hz => by
        rcases mem_union.mp (hSG_univ ▸ mem_univ z) with hzS | hzG
        · simp only [S4, mem_insert, mem_singleton] at hzS
          rcases hzS with rfl|rfl|rfl|rfl; exact absurd hz hno.1; exact absurd hz hno.2; exact absurd hz hwa_nt; exact absurd hz hwb_nt
        · exact hzG
      have hhitR : ∀ i : Fin 3, ∃ j : Fin 3, g i j ∈ t := fun i => by
        by_contra hnoR; push Not at hnoR
        have hsub : t ⊆ (Finset.univ.erase i).biUnion fun i' => t ∩ R i' := fun z hz => by
          obtain ⟨⟨i', j'⟩, _, rfl⟩ := mem_image.mp (ht_subG hz)
          exact mem_biUnion.mpr ⟨i', mem_erase.mpr ⟨fun h => hnoR j' (h ▸ hz), mem_univ i'⟩, mem_inter.mpr ⟨hz, hgR i' j'⟩⟩
        have hle := le_trans (card_le_card hsub) card_biUnion_le
        have hle2 : ∑ i' ∈ Finset.univ.erase i, (t ∩ R i').card ≤ 2 := by
          calc ∑ i' ∈ Finset.univ.erase i, (t ∩ R i').card
              ≤ ∑ _i' ∈ Finset.univ.erase i, 1 := sum_le_sum fun i' _ => hT3_le1_L4 t ht (R i') (hR_L4 i')
            _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        have h3 := (mem_filter.mp ht).2; omega
      obtain ⟨j0, hj0⟩ := hhitR 0; obtain ⟨j1, hj1⟩ := hhitR 1; obtain ⟨j2, hj2⟩ := hhitR 2
      have h01 := (hT3_g_diff t ht 0 j0 1 j1 hj0 hj1 (by simp)).2
      have h02 := (hT3_g_diff t ht 0 j0 2 j2 hj0 hj2 (by simp)).2
      have h12 := (hT3_g_diff t ht 1 j1 2 j2 hj1 hj2 (by simp)).2
      have hg01 : g 0 j0 ≠ g 1 j1 := fun h => h01_3 (hg_inj2 0 j0 1 j1 h).1
      have hg02 : g 0 j0 ≠ g 2 j2 := fun h => h02_3 (hg_inj2 0 j0 2 j2 h).1
      have hg12 : g 1 j1 ≠ g 2 j2 := fun h => h12_3 (hg_inj2 1 j1 2 j2 h).1
      have hteq : t = {g 0 j0, g 1 j1, g 2 j2} := (eq_of_subset_of_card_le
        (insert_subset hj0 (insert_subset hj1 (singleton_subset_iff.mpr hj2)))
        (by rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; rintro (h|h); exact hg01 h; exact hg02 h),
                card_pair hg12, (mem_filter.mp ht).2])).symm
      fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;> try (first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12)
      · -- {g 0 0, g 1 1, g 2 2} ⊆ B0 -> |t ∩ B0| = 3 > 1!
        have hsubB0 : t ⊆ t ∩ B0 := fun z hz => by
          rw [hteq] at hz; simp only [mem_insert, mem_singleton] at hz
          refine mem_inter.mpr ⟨hteq.symm ▸ by rcases hz with rfl|rfl|rfl <;> simp, ?_⟩
          rw [hB0_grid]; rcases hz with rfl|rfl|rfl <;> simp
        have := card_le_card hsubB0; have h3 := (mem_filter.mp ht).2; have h1 := hT3_le1_L4 t ht B0 hB0_L4; omega
      · exact hn7 (by rw [hteq]; simp [G7set])
      · exact hn7 (by rw [hteq]; simp only [G7set, mem_insert, mem_singleton]; right; right; right; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp))
      · exact hn0 (by rw [hteq]; simp [G0set])
      · exact hn0 (by rw [hteq]; simp [G0set])
      · exact hn7 (by rw [hteq]; simp only [G7set, mem_insert, mem_singleton]; right; right; left; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp))
    have hex_x : ∃ x : Fin 13, (x = v0 ∨ x = v1) ∧ x ∈ t ∧ (∀ y ∈ t.erase x, y ∈ Grid) := by
      rcases h01_or with hv0t | hv1t
      · have hv1nt : v1 ∉ t := fun h => hnstar ⟨hv0t, h⟩
        refine ⟨v0, Or.inl rfl, hv0t, fun y hy => ?_⟩
        obtain ⟨hy0, hyt⟩ := mem_erase.mp hy
        rcases mem_union.mp (hSG_univ ▸ mem_univ y) with hyS | hyG
        · simp only [S4, mem_insert, mem_singleton] at hyS
          rcases hyS with rfl|rfl|rfl|rfl; exact absurd rfl hy0; exact absurd hyt hv1nt; exact absurd hyt hwa_nt; exact absurd hyt hwb_nt
        · exact hyG
      · have hv0nt : v0 ∉ t := fun h => hnstar ⟨h, hv1t⟩
        refine ⟨v1, Or.inr rfl, hv1t, fun y hy => ?_⟩
        obtain ⟨hy1, hyt⟩ := mem_erase.mp hy
        rcases mem_union.mp (hSG_univ ▸ mem_univ y) with hyS | hyG
        · simp only [S4, mem_insert, mem_singleton] at hyS
          rcases hyS with rfl|rfl|rfl|rfl; exact absurd hyt hv0nt; exact absurd rfl hy1; exact absurd hyt hwa_nt; exact absurd hyt hwb_nt
        · exact hyG
    obtain ⟨x, hx01, hxt, hsubG⟩ := hex_x
    have h2 : (t.erase x).card = 2 := by rw [card_erase_of_mem hxt, (mem_filter.mp ht).2]
    obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hpE : p ∈ t.erase x := by rw [hpq_eq]; simp
    have hqE : q ∈ t.erase x := by rw [hpq_eq]; simp
    obtain ⟨⟨i1, j1⟩, _, rfl⟩ := mem_image.mp (hsubG p hpE)
    obtain ⟨⟨i2, j2⟩, _, rfl⟩ := mem_image.mp (hsubG q hqE)
    have hdiff := hT3_g_diff t ht i1 j1 i2 j2 (mem_erase.mp hpE).2 (mem_erase.mp hqE).2
      (fun h => hpq (congrArg (fun p : Fin 3 × Fin 3 => g p.1 p.2) h))
    exact ⟨x, hx01, i1, j1, i2, j2, hdiff.1, hdiff.2, by rw [← insert_erase hxt, hpq_eq]⟩
  -- Missing row mr and missing col mc for every t ∈ Grc
  have hmiss_ex : ∀ t ∈ Grc, (∃ r : Fin 3, Disjoint t (R r)) ∧ (∃ c : Fin 3, Disjoint t (C c)) := by
    intro t htG
    obtain ⟨x, hx01, i1, j1, i2, j2, hi12, hj12, hteq⟩ := hGrc_struct t htG
    have h3r : ∃ r : Fin 3, r ≠ i1 ∧ r ≠ i2 := by
      obtain ⟨y, z, h1y, h1z, hyz⟩ := fin3_other_two i1
      by_cases h : i2 = y; exact ⟨z, h1z.symm, h ▸ hyz.symm⟩; exact ⟨y, h1y.symm, Ne.symm h⟩
    have h3c : ∃ c : Fin 3, c ≠ j1 ∧ c ≠ j2 := by
      obtain ⟨y, z, h1y, h1z, hyz⟩ := fin3_other_two j1
      by_cases h : j2 = y; exact ⟨z, h1z.symm, h ▸ hyz.symm⟩; exact ⟨y, h1y.symm, Ne.symm h⟩
    obtain ⟨r, hr1, hr2⟩ := h3r; obtain ⟨c, hc1, hc2⟩ := h3c
    have hx_nR : x ∉ R r := fun h => by rcases hx01 with rfl|rfl; exact hv0_nL4 (R r) (hR_L4 r) h; exact hv1_nB6 (R r) (hR_B6 r) h
    have hx_nC : x ∉ C c := fun h => by rcases hx01 with rfl|rfl; exact hv0_nL4 (C c) (hC_L4 c) h; exact hv1_nB6 (C c) (hC_B6 c) h
    refine ⟨⟨r, ?_⟩, ⟨c, ?_⟩⟩
    · rw [hteq, hR_eq r, Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl|rfl|rfl
      · exact hx_nR (hR_eq r ▸ by rcases hz2 with rfl|rfl|rfl|rfl <;> simp)
      · rcases hz2 with h|h|h|h; exact (hg_n4 i1 j1).2.2.1 h
        all_goals exact hr1 (hg_inj2 _ _ _ _ h).1.symm
      · rcases hz2 with h|h|h|h; exact (hg_n4 i2 j2).2.2.1 h
        all_goals exact hr2 (hg_inj2 _ _ _ _ h).1.symm
    · rw [hteq, hC_eq c, Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl|rfl|rfl
      · exact hx_nC (hC_eq c ▸ by rcases hz2 with rfl|rfl|rfl|rfl <;> simp)
      · rcases hz2 with h|h|h|h; exact (hg_n4 i1 j1).2.2.2 h
        all_goals exact hc1 (hg_inj2 _ _ _ _ h).2.symm
      · rcases hz2 with h|h|h|h; exact (hg_n4 i2 j2).2.2.2 h
        all_goals exact hc2 (hg_inj2 _ _ _ _ h).2.symm
  obtain ⟨mr, hmr_disj⟩ : ∃ mr : Block13 → Fin 3, ∀ t ∈ Grc, Disjoint t (R (mr t)) :=
    ⟨fun t => if h : t ∈ Grc then (hmiss_ex t h).1.choose else 0,
     fun t ht => by dsimp only; rw [dif_pos ht]; exact (hmiss_ex t ht).1.choose_spec⟩
  obtain ⟨mc, hmc_disj⟩ : ∃ mc : Block13 → Fin 3, ∀ t ∈ Grc, Disjoint t (C (mc t)) :=
    ⟨fun t => if h : t ∈ Grc then (hmiss_ex t h).2.choose else 0,
     fun t ht => by dsimp only; rw [dif_pos ht]; exact (hmiss_ex t ht).2.choose_spec⟩
  -- Identical 2x2 diagonal characterization and ¬HasRCR, ¬HasCRC, ¬HasDoubleP3 on Grc!
  have hGrc_2x2 : ∀ t ∈ Grc, ∀ r0 c0 : Fin 3, mr t = r0 → mc t = c0 →
      ∀ r1 r2 c1 c2 : Fin 3, r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ∃ x : Fin 13, (x = v0 ∨ x = v1) ∧ (t = {x, g r1 c1, g r2 c2} ∨ t = {x, g r1 c2, g r2 c1}) := by
    intro t htG r0 c0 hmr hmc r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    obtain ⟨x, hx01, i1, j1, i2, j2, hi12, hj12, hteq⟩ := hGrc_struct t htG
    have hg1t : g i1 j1 ∈ t := by rw [hteq]; simp
    have hg2t : g i2 j2 ∈ t := by rw [hteq]; simp
    have hi1_ne : i1 ≠ r0 := fun h => Finset.disjoint_left.mp (hmr ▸ hmr_disj t htG) hg1t (h ▸ hgR i1 j1)
    have hi2_ne : i2 ≠ r0 := fun h => Finset.disjoint_left.mp (hmr ▸ hmr_disj t htG) hg2t (h ▸ hgR i2 j2)
    have hj1_ne : j1 ≠ c0 := fun h => Finset.disjoint_left.mp (hmc ▸ hmc_disj t htG) hg1t (h ▸ hgC i1 j1)
    have hj2_ne : j2 ≠ c0 := fun h => Finset.disjoint_left.mp (hmc ▸ hmc_disj t htG) hg2t (h ▸ hgC i2 j2)
    refine ⟨x, hx01, ?_⟩
    rcases fin3_ne_pair i1 r0 r1 r2 hr01 hr02 hr12 hi1_ne with hi1 | hi1 <;>
    rcases fin3_ne_pair i2 r0 r1 r2 hr01 hr02 hr12 hi2_ne with hi2 | hi2
    · exact absurd (hi1.trans hi2.symm) hi12
    · rcases fin3_ne_pair j1 c0 c1 c2 hc01 hc02 hc12 hj1_ne with hj1 | hj1 <;>
      rcases fin3_ne_pair j2 c0 c1 c2 hc01 hc02 hc12 hj2_ne with hj2 | hj2
      · exact absurd (hj1.trans hj2.symm) hj12
      · exact Or.inl (by rw [hteq, hi1, hi2, hj1, hj2])
      · exact Or.inr (by rw [hteq, hi1, hi2, hj1, hj2])
      · exact absurd (hj1.trans hj2.symm) hj12
    · rcases fin3_ne_pair j1 c0 c1 c2 hc01 hc02 hc12 hj1_ne with hj1 | hj1 <;>
      rcases fin3_ne_pair j2 c0 c1 c2 hc01 hc02 hc12 hj2_ne with hj2 | hj2
      · exact absurd (hj1.trans hj2.symm) hj12
      · exact Or.inr (by rw [hteq, hi1, hi2, hj1, hj2]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), by rintro (h|h|h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
      · exact Or.inl (by rw [hteq, hi1, hi2, hj1, hj2]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), by rintro (h|h|h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
      · exact absurd (hj1.trans hj2.symm) hj12
    · exact absurd (hi1.trans hi2.symm) hi12
  let Rrel : Block13 → Block13 → Prop := fun a b => (a ∩ b).Nonempty ∧ mr a = mr b
  let Crel : Block13 → Block13 → Prop := fun a b => (a ∩ b).Nonempty ∧ mc a = mc b
  have hno_same_diag : ∀ b c : Block13, b ∈ Grc → c ∈ Grc → b ≠ c →
      ∀ xb xc p q : Fin 13, p ≠ q → b = {xb, p, q} → c = {xc, p, q} → False := by
    intro b c hb hc hne xb xc p q hpq hbe hce
    have hsub : ({p, q} : Block13) ⊆ b ∩ c :=
      insert_subset (mem_inter.mpr ⟨by rw [hbe]; simp, by rw [hce]; simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hbe]; simp, by rw [hce]; simp⟩))
    have := card_le_card hsub; rw [card_pair hpq] at this
    have := hlin b (mem_filter.mp (mem_filter.mp hb).1).1 c (mem_filter.mp (mem_filter.mp hc).1).1 hne; omega
  have hDP3 : ∀ a ∈ Grc, ∀ b ∈ Grc, ∀ c ∈ Grc, a ≠ b → a ≠ c → b ≠ c →
      Rrel a b → Crel a b → Rrel b c → Crel b c → False := by
    intro a ha b hb c hc hab hac hbc hRab hCab hRbc hCbc
    obtain ⟨r1, r2, hr01, hr02, hr12⟩ := fin3_other_two (mr a)
    obtain ⟨c1, c2, hc01, hc02, hc12⟩ := fin3_other_two (mc a)
    obtain ⟨xa, _, hca⟩ := hGrc_2x2 a ha (mr a) (mc a) rfl rfl r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    obtain ⟨xb, _, hcb⟩ := hGrc_2x2 b hb (mr a) (mc a) hRab.2.symm hCab.2.symm r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    obtain ⟨xc, _, hcc⟩ := hGrc_2x2 c hc (mr a) (mc a) (hRbc.2.symm.trans hRab.2.symm) (hCbc.2.symm.trans hCab.2.symm) r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    have hne1 : g r1 c1 ≠ g r2 c2 := fun h => hr12 (hg_inj2 _ _ _ _ h).1
    have hne2 : g r1 c2 ≠ g r2 c1 := fun h => hr12 (hg_inj2 _ _ _ _ h).1
    rcases hca with hae|hae <;> rcases hcb with hbe|hbe <;> rcases hcc with hce|hce
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne1 hae hbe
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne1 hae hbe
    · exact hno_same_diag a c ha hc hac xa xc _ _ hne1 hae hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne2 hbe hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne1 hbe hce
    · exact hno_same_diag a c ha hc hac xa xc _ _ hne2 hae hce
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne2 hae hbe
    · exact hno_same_diag a b ha hb hab xa xb _ _ hne2 hae hbe
  have hRCR : ∀ a ∈ Grc, ∀ b ∈ Grc, ∀ c ∈ Grc, a ≠ b → a ≠ c → b ≠ c →
      Rrel a b → Crel b c → Rrel c a → False := by
    intro a ha b hb c hc hab hac hbc hRab hCbc hRca
    obtain ⟨r1, r2, hr01, hr02, hr12⟩ := fin3_other_two (mr a)
    obtain ⟨c1, c2, hc01, hc02, hc12⟩ := fin3_other_two (mc b)
    obtain ⟨xb, hxb01, hcb⟩ := hGrc_2x2 b hb (mr a) (mc b) hRab.2.symm rfl r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    obtain ⟨xc, hxc01, hcc⟩ := hGrc_2x2 c hc (mr a) (mc b) hRca.2 hCbc.2.symm r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    have hne1 : g r1 c1 ≠ g r2 c2 := fun h => hr12 (hg_inj2 _ _ _ _ h).1
    have hne2 : g r1 c2 ≠ g r2 c1 := fun h => hr12 (hg_inj2 _ _ _ _ h).1
    have hkill : ∀ d1 d2 : Block13, d1 ∈ Grc → d2 ∈ Grc → a ≠ d1 → a ≠ d2 →
        (a ∩ d1).Nonempty → (a ∩ d2).Nonempty → (d1 ∩ d2).Nonempty →
        ∀ x1 x2 : Fin 13, (x1 = v0 ∨ x1 = v1) → (x2 = v0 ∨ x2 = v1) →
        d1 = {x1, g r1 c1, g r2 c2} → d2 = {x2, g r1 c2, g r2 c1} → False := by
      intro d1 d2 hd1 hd2 ha1 ha2 hi1 hi2 hi12 x1 x2 hx1 hx2 hd1e hd2e
      have hxn_g : ∀ i j : Fin 3, ∀ x : Fin 13, (x = v0 ∨ x = v1) → g i j ≠ x := fun i j x hx h => by
        rcases hx with rfl|rfl; exact (hg_n4 i j).1 h; exact (hg_n4 i j).2.1 h
      have hx12 : x1 = x2 := by
        obtain ⟨z, hz⟩ := hi12; obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
        rw [hd1e] at hz1; rw [hd2e] at hz2; simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl|rfl|rfl <;> rcases hz2 with h|h|h
        · exact h
        · exact absurd h.symm (hxn_g r1 c2 z hx1)
        · exact absurd h.symm (hxn_g r2 c1 z hx1)
        · exact absurd h (hxn_g r1 c1 x2 hx2)
        · exact absurd (hg_inj2 _ _ _ _ h).2 hc12
        · exact absurd (hg_inj2 _ _ _ _ h).1 hr12
        · exact absurd h (hxn_g r2 c2 x2 hx2)
        · exact absurd (hg_inj2 _ _ _ _ h).1 hr12.symm
        · exact absurd (hg_inj2 _ _ _ _ h).2 hc12.symm
      subst hx12
      obtain ⟨xa, _, i1, j1, i2, j2, _, hj12a, hae⟩ := hGrc_struct a ha
      have hg1a : g i1 j1 ∈ a := by rw [hae]; simp
      have hg2a : g i2 j2 ∈ a := by rw [hae]; simp
      have ha_nr : i1 ≠ mr a ∧ i2 ≠ mr a :=
        ⟨fun h => Finset.disjoint_left.mp (hmr_disj a ha) hg1a (h ▸ hgR i1 j1),
         fun h => Finset.disjoint_left.mp (hmr_disj a ha) hg2a (h ▸ hgR i2 j2)⟩
      by_cases hx1a : x1 ∈ a
      · have hmiss_d : ∀ d ∈ Grc, a ≠ d → x1 ∈ d → ∀ z ∈ d, z ≠ x1 → z ∉ a := fun d hd had hx1d z hzd hzx hza => by
          have hsub : ({x1, z} : Block13) ⊆ a ∩ d := insert_subset (mem_inter.mpr ⟨hx1a, hx1d⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hza, hzd⟩))
          have := card_le_card hsub; rw [card_pair hzx.symm] at this
          have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 d (mem_filter.mp (mem_filter.mp hd).1).1 had; omega
        have hnot4 : g r1 c1 ∉ a ∧ g r2 c2 ∉ a ∧ g r1 c2 ∉ a ∧ g r2 c1 ∉ a :=
          ⟨hmiss_d d1 hd1 ha1 (by rw [hd1e]; simp) (g r1 c1) (by rw [hd1e]; simp) (hxn_g r1 c1 x1 hx1),
           hmiss_d d1 hd1 ha1 (by rw [hd1e]; simp) (g r2 c2) (by rw [hd1e]; simp) (hxn_g r2 c2 x1 hx1),
           hmiss_d d2 hd2 ha2 (by rw [hd2e]; simp) (g r1 c2) (by rw [hd2e]; simp) (hxn_g r1 c2 x1 hx1),
           hmiss_d d2 hd2 ha2 (by rw [hd2e]; simp) (g r2 c1) (by rw [hd2e]; simp) (hxn_g r2 c1 x1 hx1)⟩
        have hcol_eq : ∀ i j : Fin 3, i ≠ mr a → g i j ∈ a → j = mc b := fun i j hi hga => by
          by_contra hnc
          rcases fin3_ne_pair i (mr a) r1 r2 hr01 hr02 hr12 hi with rfl|rfl <;>
          rcases fin3_ne_pair j (mc b) c1 c2 hc01 hc02 hc12 hnc with rfl|rfl
          · exact hnot4.1 hga
          · exact hnot4.2.2.1 hga
          · exact hnot4.2.2.2 hga
          · exact hnot4.2.1 hga
        exact hj12a ((hcol_eq i1 j1 ha_nr.1 hg1a).trans (hcol_eq i2 j2 ha_nr.2 hg2a).symm)
      · obtain ⟨p, hp⟩ := hi1; obtain ⟨hpa, hp1⟩ := mem_inter.mp hp
        obtain ⟨q, hq⟩ := hi2; obtain ⟨hqa, hq2⟩ := mem_inter.mp hq
        rw [hd1e] at hp1; rw [hd2e] at hq2; simp only [mem_insert, mem_singleton] at hp1 hq2
        rcases hp1 with rfl|rfl|rfl
        · exact hx1a hpa
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r1 c2 hpa hqa (by simp [hc12])).1 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r2 c1 hpa hqa (by simp [hr12])).2 rfl
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r1 c2 hpa hqa (by simp [hr12.symm])).2 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r2 c1 hpa hqa (by simp [hc12.symm])).1 rfl
    rcases hcb with hbe|hbe <;> rcases hcc with hce|hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne1 hbe hce
    · exact hkill b c hb hc hab hac hRab.1 (inter_comm c a ▸ hRca.1) hCbc.1 xb xc hxb01 hxc01 hbe hce
    · exact hkill c b hc hb hac hab (inter_comm c a ▸ hRca.1) hRab.1 (inter_comm b c ▸ hCbc.1) xc xb hxc01 hxb01 hce hbe
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne2 hbe hce
  have hCRC : ∀ a ∈ Grc, ∀ b ∈ Grc, ∀ c ∈ Grc, a ≠ b → a ≠ c → b ≠ c →
      Crel a b → Rrel b c → Crel c a → False := by
    intro a ha b hb c hc hab hac hbc hCab hRbc hCca
    obtain ⟨r1, r2, hr01, hr02, hr12⟩ := fin3_other_two (mr b)
    obtain ⟨c1, c2, hc01, hc02, hc12⟩ := fin3_other_two (mc a)
    obtain ⟨xb, hxb01, hcb⟩ := hGrc_2x2 b hb (mr b) (mc a) rfl hCab.2.symm r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    obtain ⟨xc, hxc01, hcc⟩ := hGrc_2x2 c hc (mr b) (mc a) hRbc.2.symm hCca.2 r1 r2 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12
    have hne1 : g r1 c1 ≠ g r2 c2 := fun h => hr12 (hg_inj2 _ _ _ _ h).1
    have hne2 : g r1 c2 ≠ g r2 c1 := fun h => hr12 (hg_inj2 _ _ _ _ h).1
    have hkill : ∀ d1 d2 : Block13, d1 ∈ Grc → d2 ∈ Grc → a ≠ d1 → a ≠ d2 →
        (a ∩ d1).Nonempty → (a ∩ d2).Nonempty → (d1 ∩ d2).Nonempty →
        ∀ x1 x2 : Fin 13, (x1 = v0 ∨ x1 = v1) → (x2 = v0 ∨ x2 = v1) →
        d1 = {x1, g r1 c1, g r2 c2} → d2 = {x2, g r1 c2, g r2 c1} → False := by
      intro d1 d2 hd1 hd2 ha1 ha2 hi1 hi2 hi12 x1 x2 hx1 hx2 hd1e hd2e
      have hxn_g : ∀ i j : Fin 3, ∀ x : Fin 13, (x = v0 ∨ x = v1) → g i j ≠ x := fun i j x hx h => by
        rcases hx with rfl|rfl; exact (hg_n4 i j).1 h; exact (hg_n4 i j).2.1 h
      have hx12 : x1 = x2 := by
        obtain ⟨z, hz⟩ := hi12; obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
        rw [hd1e] at hz1; rw [hd2e] at hz2; simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl|rfl|rfl <;> rcases hz2 with h|h|h
        · exact h
        · exact absurd h.symm (hxn_g r1 c2 z hx1)
        · exact absurd h.symm (hxn_g r2 c1 z hx1)
        · exact absurd h (hxn_g r1 c1 x2 hx2)
        · exact absurd (hg_inj2 _ _ _ _ h).2 hc12
        · exact absurd (hg_inj2 _ _ _ _ h).1 hr12
        · exact absurd h (hxn_g r2 c2 x2 hx2)
        · exact absurd (hg_inj2 _ _ _ _ h).1 hr12.symm
        · exact absurd (hg_inj2 _ _ _ _ h).2 hc12.symm
      subst hx12
      obtain ⟨xa, _, i1, j1, i2, j2, hi12a, _, hae⟩ := hGrc_struct a ha
      have hg1a : g i1 j1 ∈ a := by rw [hae]; simp
      have hg2a : g i2 j2 ∈ a := by rw [hae]; simp
      have ha_nc : j1 ≠ mc a ∧ j2 ≠ mc a :=
        ⟨fun h => Finset.disjoint_left.mp (hmc_disj a ha) hg1a (h ▸ hgC i1 j1),
         fun h => Finset.disjoint_left.mp (hmc_disj a ha) hg2a (h ▸ hgC i2 j2)⟩
      by_cases hx1a : x1 ∈ a
      · have hmiss_d : ∀ d ∈ Grc, a ≠ d → x1 ∈ d → ∀ z ∈ d, z ≠ x1 → z ∉ a := fun d hd had hx1d z hzd hzx hza => by
          have hsub : ({x1, z} : Block13) ⊆ a ∩ d := insert_subset (mem_inter.mpr ⟨hx1a, hx1d⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hza, hzd⟩))
          have := card_le_card hsub; rw [card_pair hzx.symm] at this
          have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 d (mem_filter.mp (mem_filter.mp hd).1).1 had; omega
        have hnot4 : g r1 c1 ∉ a ∧ g r2 c2 ∉ a ∧ g r1 c2 ∉ a ∧ g r2 c1 ∉ a :=
          ⟨hmiss_d d1 hd1 ha1 (by rw [hd1e]; simp) (g r1 c1) (by rw [hd1e]; simp) (hxn_g r1 c1 x1 hx1),
           hmiss_d d1 hd1 ha1 (by rw [hd1e]; simp) (g r2 c2) (by rw [hd1e]; simp) (hxn_g r2 c2 x1 hx1),
           hmiss_d d2 hd2 ha2 (by rw [hd2e]; simp) (g r1 c2) (by rw [hd2e]; simp) (hxn_g r1 c2 x1 hx1),
           hmiss_d d2 hd2 ha2 (by rw [hd2e]; simp) (g r2 c1) (by rw [hd2e]; simp) (hxn_g r2 c1 x1 hx1)⟩
        have hrow_eq : ∀ i j : Fin 3, j ≠ mc a → g i j ∈ a → i = mr b := fun i j hj hga => by
          by_contra hnr
          rcases fin3_ne_pair i (mr b) r1 r2 hr01 hr02 hr12 hnr with rfl|rfl <;>
          rcases fin3_ne_pair j (mc a) c1 c2 hc01 hc02 hc12 hj with rfl|rfl
          · exact hnot4.1 hga
          · exact hnot4.2.2.1 hga
          · exact hnot4.2.2.2 hga
          · exact hnot4.2.1 hga
        exact hi12a ((hrow_eq i1 j1 ha_nc.1 hg1a).trans (hrow_eq i2 j2 ha_nc.2 hg2a).symm)
      · obtain ⟨p, hp⟩ := hi1; obtain ⟨hpa, hp1⟩ := mem_inter.mp hp
        obtain ⟨q, hq⟩ := hi2; obtain ⟨hqa, hq2⟩ := mem_inter.mp hq
        rw [hd1e] at hp1; rw [hd2e] at hq2; simp only [mem_insert, mem_singleton] at hp1 hq2
        rcases hp1 with rfl|rfl|rfl
        · exact hx1a hpa
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r1 c2 hpa hqa (by simp [hc12])).1 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r1 c1 r2 c1 hpa hqa (by simp [hr12])).2 rfl
        · rcases hq2 with rfl|rfl|rfl
          · exact hx1a hqa
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r1 c2 hpa hqa (by simp [hr12.symm])).2 rfl
          · exact (hT3_g_diff a (mem_filter.mp ha).1 r2 c2 r2 c1 hpa hqa (by simp [hc12.symm])).1 rfl
    rcases hcb with hbe|hbe <;> rcases hcc with hce|hce
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne1 hbe hce
    · exact hkill b c hb hc hab hac hCab.1 (inter_comm c a ▸ hCca.1) hRbc.1 xb xc hxb01 hxc01 hbe hce
    · exact hkill c b hc hb hac hab (inter_comm c a ▸ hCca.1) hCab.1 (inter_comm b c ▸ hRbc.1) xc xb hxc01 hxb01 hce hbe
    · exact hno_same_diag b c hb hc hbc xb xc _ _ hne2 hbe hce
  -- 4. Tstar has card <= 1!
  have hTstar_le1 : Tstar.card ≤ 1 := by
    by_contra h2
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < Tstar.card)
    obtain ⟨t2, ht2, h21⟩ := Finset.exists_mem_ne (by omega : 1 < Tstar.card) t1
    obtain ⟨ht1', h10, h11⟩ := mem_filter.mp ht1; obtain ⟨ht2', h20, h21'⟩ := mem_filter.mp ht2
    have hsub : ({v0, v1} : Block13) ⊆ t1 ∩ t2 := insert_subset (mem_inter.mpr ⟨h10, h20⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h11, h21'⟩))
    have := card_le_card hsub; rw [card_pair hv01] at this
    have := hlin t1 (mem_filter.mp ht1').1 t2 (mem_filter.mp ht2').1 h21.symm; omega
  -- Helper to build the final 8-coloring given:
  -- (a) a valid bicoloring bf on Grc
  -- (b) if Tstar nonempty (unique ts), a color cs : Fin 8 for ts that avoids all L4 blocks hitting ts,
  --     avoids 0 (since v1 ∈ ts ∩ B0), avoids 7 if G7 nonempty, and avoids bf's colors on Grc!
  have hbuild : ∀ (bf : Block13 → Bool),
      (∀ u ∈ Grc, ∀ v ∈ Grc, u ≠ v → Rrel u v → ¬ (bf u = false ∧ bf v = false)) →
      (∀ u ∈ Grc, ∀ v ∈ Grc, u ≠ v → Crel u v → ¬ (bf u = true ∧ bf v = true)) →
      ∀ (cs : Fin 8),
      (∀ ts ∈ Tstar,
        cs ≠ 0 ∧
        (∀ i : Fin 3, (ts ∩ R i).Nonempty → cs ≠ ⟨1 + i.1, by omega⟩) ∧
        (∀ j : Fin 3, (ts ∩ C j).Nonempty → cs ≠ ⟨4 + j.1, by omega⟩) ∧
        (G7.Nonempty → cs ≠ 7) ∧
        (∀ t ∈ Grc, cs ≠ if bf t then ⟨4 + (mc t).1, by omega⟩ else ⟨1 + (mr t).1, by omega⟩)) →
      ∃ col : Block13 → Fin 8,
        ∀ a ∈ mkL3 L, ∀ b ∈ mkL3 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
    intro bf hbfR hbfC cs hcs
    let col : Block13 → Fin 8 := fun b =>
      if b = B0 then 0
      else if b = R 0 then 1 else if b = R 1 then 2 else if b = R 2 then 3
      else if b = C 0 then 4 else if b = C 1 then 5 else if b = C 2 then 6
      else if b ∈ G7 then 7
      else if b ∈ G0 then 0
      else if b ∈ Tstar then cs
      else if bf b then ⟨4 + (mc b).1, by omega⟩ else ⟨1 + (mr b).1, by omega⟩
    have hcol_B0 : col B0 = 0 := by simp only [col, ↓reduceIte]
    have hcol_R : ∀ i : Fin 3, col (R i) = ⟨1 + i.1, by omega⟩ := fun i => by
      fin_cases i
      · change col (R 0) = 1; simp only [col, if_neg (hR_neB0 0), ↓reduceIte]
      · change col (R 1) = 2; simp only [col, if_neg (hR_neB0 1), if_neg (fun h => h01_3 (hR_inj h).symm), ↓reduceIte]
      · change col (R 2) = 3; simp only [col, if_neg (hR_neB0 2), if_neg (fun h => h02_3 (hR_inj h).symm), if_neg (fun h => h12_3 (hR_inj h).symm), ↓reduceIte]
    have hcol_C : ∀ j : Fin 3, col (C j) = ⟨4 + j.1, by omega⟩ := fun j => by
      fin_cases j
      · change col (C 0) = 4; simp only [col, if_neg (hC_neB0 0), if_neg (hR_neC 0 0).symm, if_neg (hR_neC 1 0).symm, if_neg (hR_neC 2 0).symm, ↓reduceIte]
      · change col (C 1) = 5; simp only [col, if_neg (hC_neB0 1), if_neg (hR_neC 0 1).symm, if_neg (hR_neC 1 1).symm, if_neg (hR_neC 2 1).symm, if_neg (fun h => h01_3 (hC_inj h).symm), ↓reduceIte]
      · change col (C 2) = 6; simp only [col, if_neg (hC_neB0 2), if_neg (hR_neC 0 2).symm, if_neg (hR_neC 1 2).symm, if_neg (hR_neC 2 2).symm, if_neg (fun h => h02_3 (hC_inj h).symm), if_neg (fun h => h12_3 (hC_inj h).symm), ↓reduceIte]
    have h3_ne_4 : ∀ t ∈ mkT3 L, ∀ b ∈ mkL4 L, t ≠ b := fun t ht b hb h => by
      subst h; have h3 := (mem_filter.mp ht).2; have h4 := (mem_filter.mp hb).2; omega
    have hG7_n0 : ∀ t ∈ G7, t ∉ G0 := fun t h7 h0 => by
      have ha := (mem_filter.mp h7).2; have hb := (mem_filter.mp h0).2
      have hdisj : Disjoint G7set G0set := Finset.disjoint_left.mpr fun z hz1 hz2 => by
        simp only [G7set, G0set, mem_insert, mem_singleton] at hz1 hz2
        have hdisj_ne : ∀ a b : Block13, Disjoint a b → a.Nonempty → a ≠ b := fun a b hd ⟨u, hu⟩ he =>
          Finset.disjoint_left.mp hd hu (he ▸ hu)
        have hneq_S : ({v1, wa, wb} : Block13) ≠ {v0, wa, wb} := fun h => by
          have : v1 ∈ ({v0, wa, wb} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'; exact hv01 h'.symm; exact hwa_nB0 (h' ▸ hv1_B0); exact hwb_nB0 (h' ▸ hv1_B0)
        rcases hz1 with rfl|rfl|rfl|rfl <;> rcases hz2 with h|h|h
        · exact hneq_S h
        · exact hdisj_ne _ _ (hdisj_S4_g v1 (by simp [S4]) 0 1 1 2 2 0) ⟨v1, by simp⟩ h
        · exact hdisj_ne _ _ (hdisj_S4_g v1 (by simp [S4]) 0 2 1 0 2 1) ⟨v1, by simp⟩ h
        · exact hdisj_ne _ _ (hdisj_S4_g v0 (by simp [S4]) 0 0 1 2 2 1).symm ⟨g 0 0, by simp⟩ h
        · have : g 0 0 ∈ ({g 0 1, g 1 2, g 2 0} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'
          · exact h01_3 (hg_inj2 _ _ _ _ h').2
          · exact h01_3 (hg_inj2 _ _ _ _ h').1
          · exact h02_3 (hg_inj2 _ _ _ _ h').1
        · have : g 0 0 ∈ ({g 0 2, g 1 0, g 2 1} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'
          · exact h02_3 (hg_inj2 _ _ _ _ h').2
          · exact h01_3 (hg_inj2 _ _ _ _ h').1
          · exact h02_3 (hg_inj2 _ _ _ _ h').1
        · exact hdisj_ne _ _ (hdisj_S4_g v0 (by simp [S4]) 1 1 0 2 2 0).symm ⟨g 1 1, by simp⟩ h
        · have : g 1 1 ∈ ({g 0 1, g 1 2, g 2 0} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'
          · exact h01_3 (hg_inj2 _ _ _ _ h').1.symm
          · exact h12_3 (hg_inj2 _ _ _ _ h').2
          · exact h12_3 (hg_inj2 _ _ _ _ h').1
        · have : g 1 1 ∈ ({g 0 2, g 1 0, g 2 1} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'
          · exact h01_3 (hg_inj2 _ _ _ _ h').1.symm
          · exact h01_3 (hg_inj2 _ _ _ _ h').2.symm
          · exact h12_3 (hg_inj2 _ _ _ _ h').1
        · exact hdisj_ne _ _ (hdisj_S4_g v0 (by simp [S4]) 2 2 0 1 1 0).symm ⟨g 2 2, by simp⟩ h
        · have : g 2 2 ∈ ({g 0 1, g 1 2, g 2 0} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'
          · exact h02_3 (hg_inj2 _ _ _ _ h').1.symm
          · exact h12_3 (hg_inj2 _ _ _ _ h').1.symm
          · exact h02_3 (hg_inj2 _ _ _ _ h').2.symm
        · have : g 2 2 ∈ ({g 0 2, g 1 0, g 2 1} : Block13) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h'|h'|h'
          · exact h02_3 (hg_inj2 _ _ _ _ h').1.symm
          · exact h12_3 (hg_inj2 _ _ _ _ h').1.symm
          · exact h12_3 (hg_inj2 _ _ _ _ h').2.symm
      exact Finset.disjoint_left.mp hdisj ha hb
    have hTstar_n70 : ∀ t ∈ Tstar, t ∉ G7 ∧ t ∉ G0 := fun t ht => by
      obtain ⟨_, hv0t, hv1t⟩ := mem_filter.mp ht
      refine ⟨fun h7 => ?_, fun h0 => ?_⟩
      · have hm := (mem_filter.mp h7).2; simp only [G7set, mem_insert, mem_singleton] at hm
        rcases hm with h|h|h|h
        · rw [h] at hv0t; simp only [mem_insert, mem_singleton] at hv0t
          rcases hv0t with h'|h'|h'; exact hv01 h'; exact hwa_nv0 h'.symm; exact hwb_nv0 h'.symm
        · rw [h] at hv0t; simp only [mem_insert, mem_singleton] at hv0t
          rcases hv0t with h'|h'|h' <;> exact (hg_n4 _ _).1 h'.symm
        · rw [h] at hv0t; simp only [mem_insert, mem_singleton] at hv0t
          rcases hv0t with h'|h'|h' <;> exact (hg_n4 _ _).1 h'.symm
        · rw [h] at hv0t; simp only [mem_insert, mem_singleton] at hv0t
          rcases hv0t with h'|h'|h' <;> exact (hg_n4 _ _).1 h'.symm
      · exact Finset.disjoint_left.mp (hG0_disj_B0 t h0) hv1t hv1_B0
    have hcol_G7 : ∀ t ∈ G7, col t = 7 := fun t ht => by
      have h3 := (mem_filter.mp ht).1
      simp only [col, if_neg (h3_ne_4 t h3 B0 hB0_L4), if_neg (h3_ne_4 t h3 (R 0) (hR_L4 0)),
        if_neg (h3_ne_4 t h3 (R 1) (hR_L4 1)), if_neg (h3_ne_4 t h3 (R 2) (hR_L4 2)),
        if_neg (h3_ne_4 t h3 (C 0) (hC_L4 0)), if_neg (h3_ne_4 t h3 (C 1) (hC_L4 1)),
        if_neg (h3_ne_4 t h3 (C 2) (hC_L4 2)), if_pos ht]
    have hcol_G0 : ∀ t ∈ G0, col t = 0 := fun t ht => by
      have h3 := (mem_filter.mp ht).1
      have hn7 : t ∉ G7 := fun h => hG7_n0 t h ht
      simp only [col, if_neg (h3_ne_4 t h3 B0 hB0_L4), if_neg (h3_ne_4 t h3 (R 0) (hR_L4 0)),
        if_neg (h3_ne_4 t h3 (R 1) (hR_L4 1)), if_neg (h3_ne_4 t h3 (R 2) (hR_L4 2)),
        if_neg (h3_ne_4 t h3 (C 0) (hC_L4 0)), if_neg (h3_ne_4 t h3 (C 1) (hC_L4 1)),
        if_neg (h3_ne_4 t h3 (C 2) (hC_L4 2)), if_neg hn7, if_pos ht]
    have hcol_Ts : ∀ t ∈ Tstar, col t = cs := fun t ht => by
      have h3 := (mem_filter.mp ht).1
      have hn70 := hTstar_n70 t ht
      simp only [col, if_neg (h3_ne_4 t h3 B0 hB0_L4), if_neg (h3_ne_4 t h3 (R 0) (hR_L4 0)),
        if_neg (h3_ne_4 t h3 (R 1) (hR_L4 1)), if_neg (h3_ne_4 t h3 (R 2) (hR_L4 2)),
        if_neg (h3_ne_4 t h3 (C 0) (hC_L4 0)), if_neg (h3_ne_4 t h3 (C 1) (hC_L4 1)),
        if_neg (h3_ne_4 t h3 (C 2) (hC_L4 2)), if_neg hn70.1, if_neg hn70.2, if_pos ht]
    have hcol_Grc : ∀ t ∈ Grc, col t = if bf t then ⟨4 + (mc t).1, by omega⟩ else ⟨1 + (mr t).1, by omega⟩ := fun t ht => by
      obtain ⟨h3, hn7, hn0, hnstar⟩ := mem_filter.mp ht
      have hnt7 : t ∉ G7 := fun h => hn7 (mem_filter.mp h).2
      have hnt0 : t ∉ G0 := fun h => hn0 (mem_filter.mp h).2
      have hnts : t ∉ Tstar := fun h => hnstar (mem_filter.mp h).2
      simp only [col, if_neg (h3_ne_4 t h3 B0 hB0_L4), if_neg (h3_ne_4 t h3 (R 0) (hR_L4 0)),
        if_neg (h3_ne_4 t h3 (R 1) (hR_L4 1)), if_neg (h3_ne_4 t h3 (R 2) (hR_L4 2)),
        if_neg (h3_ne_4 t h3 (C 0) (hC_L4 0)), if_neg (h3_ne_4 t h3 (C 1) (hC_L4 1)),
        if_neg (h3_ne_4 t h3 (C 2) (hC_L4 2)), if_neg hnt7, if_neg hnt0, if_neg hnts]
    have hT3_cases : ∀ t ∈ mkT3 L, t ∈ G7 ∨ t ∈ G0 ∨ t ∈ Tstar ∨ t ∈ Grc := fun t ht => by
      by_cases h7 : t ∈ G7set
      · exact Or.inl (mem_filter.mpr ⟨ht, h7⟩)
      · by_cases h0 : t ∈ G0set
        · exact Or.inr (Or.inl (mem_filter.mpr ⟨ht, h0⟩))
        · by_cases hs : v0 ∈ t ∧ v1 ∈ t
          · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨ht, hs⟩)))
          · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨ht, h7, h0, hs⟩)))
    have h43 : ∀ a ∈ mkL4 L, ∀ v ∈ mkT3 L, (a ∩ v).Nonempty → col a ≠ col v := by
      intro a ha v hv hav
      rcases hT3_cases v hv with h7 | h0 | hs | hgrc
      · rw [hcol_G7 v h7]
        rcases hL4_cases a ha with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [hcol_B0]; intro h; have := congrArg Fin.val h; change 0 = 7 at this; omega
        · rw [hcol_R i]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · rw [hcol_C j]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hcol_G0 v h0]
        rcases hL4_cases a ha with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
        · obtain ⟨z, hz⟩ := hav; exact absurd (mem_inter.mp hz).1 (Finset.disjoint_left.mp (hG0_disj_B0 v h0) (mem_inter.mp hz).2)
        · rw [hcol_R i]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · rw [hcol_C j]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hcol_Ts v hs]
        have hcs' := hcs v hs
        rcases hL4_cases a ha with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [hcol_B0]; exact hcs'.1.symm
        · rw [hcol_R i]; exact (hcs'.2.1 i (inter_comm (R i) v ▸ hav)).symm
        · rw [hcol_C j]; exact (hcs'.2.2.1 j (inter_comm (C j) v ▸ hav)).symm
      · rw [hcol_Grc v hgrc]
        rcases hL4_cases a ha with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [hcol_B0]; split_ifs
          · exact fin8_0_ne_4add (mc v)
          · exact fin8_0_ne_1add (mr v)
        · rw [hcol_R i]; split_ifs
          · exact fin8_1add_ne_4add i (mc v)
          · intro h; have he : i = mr v := fin8_1add_inj h
            obtain ⟨z, hz⟩ := hav; exact Finset.disjoint_left.mp (he ▸ hmr_disj v hgrc) (mem_inter.mp hz).2 (mem_inter.mp hz).1
        · rw [hcol_C j]; split_ifs
          · intro h; have he : j = mc v := fin8_4add_inj h
            obtain ⟨z, hz⟩ := hav; exact Finset.disjoint_left.mp (he ▸ hmc_disj v hgrc) (mem_inter.mp hz).2 (mem_inter.mp hz).1
          · exact (fin8_1add_ne_4add (mr v) j).symm
    refine ⟨col, fun a ha b hb hab hi => ?_⟩
    rw [hL3_part] at ha hb
    rcases mem_union.mp ha with ha4 | ha3 <;> rcases mem_union.mp hb with hb4 | hb3
    · rcases hL4_cases a ha4 with rfl | ⟨i1, rfl⟩ | ⟨j1, rfl⟩ <;> rcases hL4_cases b hb4 with rfl | ⟨i2, rfl⟩ | ⟨j2, rfl⟩
      · exact absurd rfl hab
      · rw [hcol_B0, hcol_R i2]; exact fin8_0_ne_1add i2
      · rw [hcol_B0, hcol_C j2]; exact fin8_0_ne_4add j2
      · rw [hcol_R i1, hcol_B0]; exact (fin8_0_ne_1add i1).symm
      · rw [hcol_R i1, hcol_R i2]; intro h; exact hab (congrArg R (fin8_1add_inj h))
      · rw [hcol_R i1, hcol_C j2]; exact fin8_1add_ne_4add i1 j2
      · rw [hcol_C j1, hcol_B0]; exact (fin8_0_ne_4add j1).symm
      · rw [hcol_C j1, hcol_R i2]; exact (fin8_1add_ne_4add i2 j1).symm
      · rw [hcol_C j1, hcol_C j2]; intro h; exact hab (congrArg C (fin8_4add_inj h))
    · exact h43 a ha4 b hb3 hi
    · exact (h43 b hb4 a ha3 (inter_comm a b ▸ hi)).symm
    · rcases hT3_cases a ha3 with ha7 | ha0 | has | hag <;> rcases hT3_cases b hb3 with hb7 | hb0 | hbs | hbg
      · obtain ⟨z, hz⟩ := hi; exact absurd (mem_inter.mp hz).2 (Finset.disjoint_left.mp (hG7_disj a ha7 b hb7 hab) (mem_inter.mp hz).1)
      · rw [hcol_G7 a ha7, hcol_G0 b hb0]; exact fin8_0_ne_7.symm
      · rw [hcol_G7 a ha7, hcol_Ts b hbs]; exact ((hcs b hbs).2.2.2.1 ⟨a, ha7⟩).symm
      · rw [hcol_G7 a ha7, hcol_Grc b hbg]; split_ifs
        · exact fin8_7_ne_4add (mc b)
        · exact fin8_7_ne_1add (mr b)
      · rw [hcol_G0 a ha0, hcol_G7 b hb7]; exact fin8_0_ne_7
      · obtain ⟨z, hz⟩ := hi; exact absurd (mem_inter.mp hz).2 (Finset.disjoint_left.mp (hG0_disj a ha0 b hb0 hab) (mem_inter.mp hz).1)
      · rw [hcol_G0 a ha0, hcol_Ts b hbs]; exact (hcs b hbs).1.symm
      · rw [hcol_G0 a ha0, hcol_Grc b hbg]; split_ifs
        · exact fin8_0_ne_4add (mc b)
        · exact fin8_0_ne_1add (mr b)
      · rw [hcol_Ts a has, hcol_G7 b hb7]; exact (hcs a has).2.2.2.1 ⟨b, hb7⟩
      · rw [hcol_Ts a has, hcol_G0 b hb0]; exact (hcs a has).1
      · exact absurd (Finset.card_le_one_iff.mp hTstar_le1 has hbs) hab
      · rw [hcol_Ts a has, hcol_Grc b hbg]; exact (hcs a has).2.2.2.2 b hbg
      · rw [hcol_Grc a hag, hcol_G7 b hb7]; split_ifs
        · exact (fin8_7_ne_4add (mc a)).symm
        · exact (fin8_7_ne_1add (mr a)).symm
      · rw [hcol_Grc a hag, hcol_G0 b hb0]; split_ifs
        · exact (fin8_0_ne_4add (mc a)).symm
        · exact (fin8_0_ne_1add (mr a)).symm
      · rw [hcol_Grc a hag, hcol_Ts b hbs]; exact ((hcs b hbs).2.2.2.2 a hag).symm
      · rw [hcol_Grc a hag, hcol_Grc b hbg]
        cases h1 : bf a <;> cases h2 : bf b
        · simp only [Bool.false_eq_true, ↓reduceIte]; intro h
          exact hbfR a hag b hbg hab ⟨hi, fin8_1add_inj h⟩ ⟨h1, h2⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact fin8_1add_ne_4add (mr a) (mc b)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (fin8_1add_ne_4add (mr b) (mc a)).symm
        · simp only [↓reduceIte]; intro h
          exact hbfC a hag b hbg hab ⟨hi, fin8_4add_inj h⟩ ⟨h1, h2⟩
  -- Step 5: Pick cs and bf!
  have hRsym : ∀ u v, Rrel u v → Rrel v u := fun u v ⟨hi, he⟩ => ⟨inter_comm u v ▸ hi, he.symm⟩
  have hCsym : ∀ u v, Crel u v → Crel v u := fun u v ⟨hi, he⟩ => ⟨inter_comm u v ▸ hi, he.symm⟩
  by_cases hG7_e : ¬ G7.Nonempty
  · -- G7 = ∅ -> put Tstar on color 7!
    obtain ⟨bf, hbfR, hbfC⟩ := hrc Grc Rrel Crel hRsym hCsym (le_trans (card_le_card (filter_subset _ _)) hT3_le5) hRCR hCRC hDP3
    refine hbuild bf hbfR hbfC 7 fun ts _ => ⟨fin8_0_ne_7.symm, fun i _ => fin8_7_ne_1add i, fun j _ => fin8_7_ne_4add j, fun h => absurd h hG7_e, fun t _ => ?_⟩
    split_ifs
    · exact fin8_7_ne_4add (mc t)
    · exact fin8_7_ne_1add (mr t)
  · by_cases hTs_e : ¬ Tstar.Nonempty
    · obtain ⟨bf, hbfR, hbfC⟩ := hrc Grc Rrel Crel hRsym hCsym (le_trans (card_le_card (filter_subset _ _)) hT3_le5) hRCR hCRC hDP3
      exact hbuild bf hbfR hbfC 7 fun ts hts => absurd ⟨ts, hts⟩ hTs_e
    · push Not at hG7_e hTs_e
      obtain ⟨ts, hts⟩ := hTs_e
      obtain ⟨g7, hg7⟩ := hG7_e
      -- Grc.card <= 3!
      have hGrc_le3 : Grc.card ≤ 3 := by
        have hts_nGrc : ts ∉ Grc := fun h => (mem_filter.mp h).2.2.2 (mem_filter.mp hts).2
        have hg7_nGrc : g7 ∉ Grc := fun h => (mem_filter.mp h).2.1 (mem_filter.mp hg7).2
        have hg7_ne_ts : g7 ≠ ts := fun h => by
          have hv0g : v0 ∈ g7 := h ▸ (mem_filter.mp hts).2.1
          have hm := (mem_filter.mp hg7).2; simp only [G7set, mem_insert, mem_singleton] at hm
          rcases hm with he|he|he|he
          · rw [he] at hv0g; simp only [mem_insert, mem_singleton] at hv0g
            rcases hv0g with h'|h'|h'; exact hv01 h'; exact hwa_nv0 h'.symm; exact hwb_nv0 h'.symm
          · rw [he] at hv0g; simp only [mem_insert, mem_singleton] at hv0g; rcases hv0g with h'|h'|h' <;> exact (hg_n4 _ _).1 h'.symm
          · rw [he] at hv0g; simp only [mem_insert, mem_singleton] at hv0g; rcases hv0g with h'|h'|h' <;> exact (hg_n4 _ _).1 h'.symm
          · rw [he] at hv0g; simp only [mem_insert, mem_singleton] at hv0g; rcases hv0g with h'|h'|h' <;> exact (hg_n4 _ _).1 h'.symm
        have hsub : insert g7 (insert ts Grc) ⊆ mkT3 L :=
          insert_subset (mem_filter.mp hg7).1 (insert_subset (mem_filter.mp hts).1 (filter_subset _ _))
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hg7_ne_ts, hg7_nGrc]), card_insert_of_notMem hts_nGrc] at hle; omega
      have hts_uniq : ∀ t ∈ Tstar, t = ts := fun t ht => Finset.card_le_one_iff.mp hTstar_le1 ht hts
      -- Classify the 3rd vertex z of ts = {v0, v1, z}!
      obtain ⟨hts3, hv0ts, hv1ts⟩ := mem_filter.mp hts
      have hz_c1 : ((ts.erase v0).erase v1).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hv01.symm, hv1ts⟩), card_erase_of_mem hv0ts, (mem_filter.mp hts3).2]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hz_c1
      have hzE : z ∈ (ts.erase v0).erase v1 := hz_eq.symm ▸ mem_singleton_self z
      have hts_eq : ts = {v0, v1, z} := by rw [← insert_erase hv0ts, ← insert_erase (mem_erase.mpr ⟨hv01.symm, hv1ts⟩), hz_eq]
      have hz_ne0 : z ≠ v0 := (mem_erase.mp (mem_erase.mp hzE).2).1
      have hz_ne1 : z ≠ v1 := (mem_erase.mp hzE).1
      have hGrc_le4 : Grc.card ≤ 4 := Nat.le_trans hGrc_le3 (Nat.le_succ 3)
      have hGrc_le5 : Grc.card ≤ 5 := Nat.le_trans hGrc_le4 (Nat.le_succ 4)
      -- Helper: given r0 : Fin 3 with Disjoint ts (R r0) and (Grc.filter (mr · = r0)).card <= 1, finish via hrc_forced (swapped)!
      have hsolve_R : ∀ r0 : Fin 3, Disjoint ts (R r0) → (Grc.filter fun t => mr t = r0).card ≤ 1 →
          ∃ col : Block13 → Fin 8, ∀ a ∈ mkL3 L, ∀ b ∈ mkL3 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
        intro r0 hdisjR hle1
        by_cases h0 : (Grc.filter fun t => mr t = r0).card = 0
        · obtain ⟨bf, hbfR, hbfC⟩ := hrc Grc Rrel Crel hRsym hCsym hGrc_le5 hRCR hCRC hDP3
          refine hbuild bf hbfR hbfC ⟨1 + r0.1, fin3_1add_lt8 r0⟩ fun ts' hts' => ?_
          rw [hts_uniq ts' hts']
          refine ⟨(fin8_0_ne_1add r0).symm,
            fun i hi h => ?_, fun j _ => fin8_1add_ne_4add r0 j,
            fun _ => (fin8_7_ne_1add r0).symm, fun t ht => ?_⟩
          · have he : r0 = i := fin8_1add_inj h
            obtain ⟨u', hu'⟩ := hi; exact Finset.disjoint_left.mp (he ▸ hdisjR) (mem_inter.mp hu').1 (mem_inter.mp hu').2
          · split_ifs with hbf
            · exact fin8_1add_ne_4add r0 (mc t)
            · intro h; have he : mr t = r0 := (fin8_1add_inj h).symm
              have hpos : 0 < (Grc.filter fun t => mr t = r0).card := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, he⟩⟩
              rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
        · obtain ⟨t1, ht1_eq⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 (Nat.pos_of_ne_zero h0))
          have ht1F : t1 ∈ Grc.filter fun t => mr t = r0 := ht1_eq.symm ▸ mem_singleton_self t1
          obtain ⟨ht1G, _⟩ := mem_filter.mp ht1F
          -- Call hrc_forced with (Crel, Rrel) swapped so b' t1 = false -> bf t1 := !b' t1 = true!
          obtain ⟨b', hb't1, hb'C, hb'R⟩ := hrc_forced Grc Crel Rrel hCsym hRsym hGrc_le4 t1 ht1G hCRC hRCR
            (fun a ha b hb c hc hab hac hbc h1 h2 h3 h4 => hDP3 a ha b hb c hc hab hac hbc h2 h1 h4 h3)
          let bf : Block13 → Bool := fun t => !b' t
          have hbfR : ∀ u ∈ Grc, ∀ v ∈ Grc, u ≠ v → Rrel u v → ¬ (bf u = false ∧ bf v = false) := fun u hu v hv huv hR ⟨h1, h2⟩ =>
            hb'R u hu v hv huv hR ⟨bool_not_eq_false h1, bool_not_eq_false h2⟩
          have hbfC : ∀ u ∈ Grc, ∀ v ∈ Grc, u ≠ v → Crel u v → ¬ (bf u = true ∧ bf v = true) := fun u hu v hv huv hC ⟨h1, h2⟩ =>
            hb'C u hu v hv huv hC ⟨bool_not_eq_true h1, bool_not_eq_true h2⟩
          refine hbuild bf hbfR hbfC ⟨1 + r0.1, fin3_1add_lt8 r0⟩ fun ts' hts' => ?_
          rw [hts_uniq ts' hts']
          refine ⟨(fin8_0_ne_1add r0).symm,
            fun i hi h => ?_, fun j _ => fin8_1add_ne_4add r0 j,
            fun _ => (fin8_7_ne_1add r0).symm, fun t ht => ?_⟩
          · have he : r0 = i := fin8_1add_inj h
            obtain ⟨u', hu'⟩ := hi; exact Finset.disjoint_left.mp (he ▸ hdisjR) (mem_inter.mp hu').1 (mem_inter.mp hu').2
          · split_ifs with hbf
            · exact fin8_1add_ne_4add r0 (mc t)
            · intro h; have he : mr t = r0 := (fin8_1add_inj h).symm
              have htt1 : t = t1 := mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ht, he⟩)
              subst htt1; exact hbf (by change (!(b' t)) = true; rw [hb't1]; rfl)
      -- Helper: given c0 : Fin 3 with Disjoint ts (C c0) and (Grc.filter (mc · = c0)).card <= 1, finish via hrc_forced!
      have hsolve_C : ∀ c0 : Fin 3, Disjoint ts (C c0) → (Grc.filter fun t => mc t = c0).card ≤ 1 →
          ∃ col : Block13 → Fin 8, ∀ a ∈ mkL3 L, ∀ b ∈ mkL3 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
        intro c0 hdisjC hle1
        by_cases h0 : (Grc.filter fun t => mc t = c0).card = 0
        · obtain ⟨bf, hbfR, hbfC⟩ := hrc Grc Rrel Crel hRsym hCsym hGrc_le5 hRCR hCRC hDP3
          refine hbuild bf hbfR hbfC ⟨4 + c0.1, fin3_4add_lt8 c0⟩ fun ts' hts' => ?_
          rw [hts_uniq ts' hts']
          refine ⟨(fin8_0_ne_4add c0).symm,
            fun i _ => (fin8_1add_ne_4add i c0).symm, fun j hj h => ?_,
            fun _ => (fin8_7_ne_4add c0).symm, fun t ht => ?_⟩
          · have he : c0 = j := fin8_4add_inj h
            obtain ⟨u', hu'⟩ := hj; exact Finset.disjoint_left.mp (he ▸ hdisjC) (mem_inter.mp hu').1 (mem_inter.mp hu').2
          · split_ifs with hbf
            · intro h; have he : mc t = c0 := (fin8_4add_inj h).symm
              have hpos : 0 < (Grc.filter fun t => mc t = c0).card := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, he⟩⟩
              rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
            · exact (fin8_1add_ne_4add (mr t) c0).symm
        · obtain ⟨t1, ht1_eq⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 (Nat.pos_of_ne_zero h0))
          have ht1F : t1 ∈ Grc.filter fun t => mc t = c0 := ht1_eq.symm ▸ mem_singleton_self t1
          obtain ⟨ht1G, _⟩ := mem_filter.mp ht1F
          obtain ⟨bf, hbft1, hbfR, hbfC⟩ := hrc_forced Grc Rrel Crel hRsym hCsym hGrc_le4 t1 ht1G hRCR hCRC hDP3
          refine hbuild bf hbfR hbfC ⟨4 + c0.1, fin3_4add_lt8 c0⟩ fun ts' hts' => ?_
          rw [hts_uniq ts' hts']
          refine ⟨(fin8_0_ne_4add c0).symm,
            fun i _ => (fin8_1add_ne_4add i c0).symm, fun j hj h => ?_,
            fun _ => (fin8_7_ne_4add c0).symm, fun t ht => ?_⟩
          · have he : c0 = j := fin8_4add_inj h
            obtain ⟨u', hu'⟩ := hj; exact Finset.disjoint_left.mp (he ▸ hdisjC) (mem_inter.mp hu').1 (mem_inter.mp hu').2
          · split_ifs with hbf
            · intro h; have he : mc t = c0 := (fin8_4add_inj h).symm
              have htt1 : t = t1 := mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ht, he⟩)
              subst htt1; rw [hbft1] at hbf; exact Bool.false_ne_true hbf
            · exact (fin8_1add_ne_4add (mr t) c0).symm
      -- Pigeonhole: for ANY two distinct indices a ≠ b : Fin 3 and any map f : Block13 → Fin 3 on Grc (card <= 3),
      -- at least one of a, b has <= 1 preimage in Grc!
      have hpig2 : ∀ (f : Block13 → Fin 3) (a b : Fin 3), a ≠ b →
          (Grc.filter fun t => f t = a).card ≤ 1 ∨ (Grc.filter fun t => f t = b).card ≤ 1 := fun f a b hab => by
        by_contra hno; push Not at hno
        have hdisj : Disjoint (Grc.filter fun t => f t = a) (Grc.filter fun t => f t = b) :=
          Finset.disjoint_left.mpr fun t h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hle := card_le_card (union_subset (filter_subset (fun t => f t = a) Grc) (filter_subset (fun t => f t = b) Grc))
        rw [card_union_of_disjoint hdisj] at hle
        exact Nat.not_lt_of_le (Nat.le_trans (Nat.add_le_add hno.1 hno.2) hle) (Nat.lt_succ_of_le hGrc_le3)
      -- Dispatch on z ∈ S4 ∪ Grid!
      rcases mem_union.mp (hSG_univ ▸ mem_univ z) with hzS | hzG
      · simp only [S4, mem_insert, mem_singleton] at hzS
        rcases hzS with rfl|rfl|rfl|rfl
        · exact absurd rfl hz_ne0
        · exact absurd rfl hz_ne1
        · -- z = wa: ts = {v0, v1, wa} misses ALL THREE C 0, C 1, C 2!
          have hdisjC : ∀ j : Fin 3, Disjoint ts (C j) := fun j => by
            rw [hts_eq, Finset.disjoint_left]; intro y hy1 hy2
            simp only [mem_insert, mem_singleton] at hy1
            rcases hy1 with rfl|rfl|rfl
            · exact hv0_nL4 (C j) (hC_L4 j) hy2
            · exact hv1_nB6 (C j) (hC_B6 j) hy2
            · exact hC_nwa j hy2
          rcases hpig2 mc 0 1 h01_3 with h | h
          · exact hsolve_C 0 (hdisjC 0) h
          · exact hsolve_C 1 (hdisjC 1) h
        · -- z = wb: ts = {v0, v1, wb} misses ALL THREE R 0, R 1, R 2!
          have hdisjR : ∀ i : Fin 3, Disjoint ts (R i) := fun i => by
            rw [hts_eq, Finset.disjoint_left]; intro y hy1 hy2
            simp only [mem_insert, mem_singleton] at hy1
            rcases hy1 with rfl|rfl|rfl
            · exact hv0_nL4 (R i) (hR_L4 i) hy2
            · exact hv1_nB6 (R i) (hR_B6 i) hy2
            · exact hR_nwb i hy2
          rcases hpig2 mr 0 1 h01_3 with h | h
          · exact hsolve_R 0 (hdisjR 0) h
          · exact hsolve_R 1 (hdisjR 1) h
      · -- z = g i j: ts misses BOTH R r1 and R r2 (the 2 rows ≠ i)!
        obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hzG
        obtain ⟨r1, r2, hir1, hir2, hr12⟩ := fin3_other_two i
        have hdisjR : ∀ r : Fin 3, r ≠ i → Disjoint ts (R r) := fun r hri => by
          rw [hts_eq, Finset.disjoint_left]; intro y hy1 hy2
          simp only [mem_insert, mem_singleton] at hy1
          rcases hy1 with rfl|rfl|rfl
          · exact hv0_nL4 (R r) (hR_L4 r) hy2
          · exact hv1_nB6 (R r) (hR_B6 r) hy2
          · rw [hR_eq r] at hy2; simp only [mem_insert, mem_singleton] at hy2
            rcases hy2 with h|h|h|h
            · exact (hg_n4 i j).2.2.1 h
            · exact hri (hg_inj2 _ _ _ _ h).1.symm
            · exact hri (hg_inj2 _ _ _ _ h).1.symm
            · exact hri (hg_inj2 _ _ _ _ h).1.symm
        rcases hpig2 mr r1 r2 hr12 with h | h
        · exact hsolve_R r1 (hdisjR r1 hir1.symm) h
        · exact hsolve_R r2 (hdisjR r2 hir2.symm) h

end E19H44H2R1CaseC

section
open Finset

namespace E19H44H2R1Leaf3Main

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkT3 (L : Finset Block13) := L.filter fun b => b.card = 3
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private lemma fin5_card_eq (s : Finset Block13) (hs : s.card = 5) :
    ∃ f : Fin 5 → Block13, (∀ k, f k ∈ s) ∧ Function.Injective f := by
  classical
  have h1 : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := h1
  have h2 : (s.erase a0).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem ha0, hs]; omega)
  obtain ⟨a1, ha1⟩ := h2
  have h3 : ((s.erase a0).erase a1).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem ha1, card_erase_of_mem ha0, hs]; omega)
  obtain ⟨a2, ha2⟩ := h3
  have h4 : (((s.erase a0).erase a1).erase a2).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem ha2, card_erase_of_mem ha1, card_erase_of_mem ha0, hs]; omega)
  obtain ⟨a3, ha3⟩ := h4
  have h5 : ((((s.erase a0).erase a1).erase a2).erase a3).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem ha3, card_erase_of_mem ha2, card_erase_of_mem ha1, card_erase_of_mem ha0, hs]; omega)
  obtain ⟨a4, ha4⟩ := h5
  have h10 : a1 ≠ a0 := (mem_erase.mp ha1).1
  have ha1s : a1 ∈ s := (mem_erase.mp ha1).2
  have h21 : a2 ≠ a1 := (mem_erase.mp ha2).1
  have h20 : a2 ≠ a0 := (mem_erase.mp (mem_erase.mp ha2).2).1
  have ha2s : a2 ∈ s := (mem_erase.mp (mem_erase.mp ha2).2).2
  have h32 : a3 ≠ a2 := (mem_erase.mp ha3).1
  have h31 : a3 ≠ a1 := (mem_erase.mp (mem_erase.mp ha3).2).1
  have h30 : a3 ≠ a0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha3).2).2).1
  have ha3s : a3 ∈ s := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha3).2).2).2
  have h43 : a4 ≠ a3 := (mem_erase.mp ha4).1
  have h42 : a4 ≠ a2 := (mem_erase.mp (mem_erase.mp ha4).2).1
  have h41 : a4 ≠ a1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha4).2).2).1
  have h40 : a4 ≠ a0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ha4).2).2).2).1
  have ha4s : a4 ∈ s := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ha4).2).2).2).2
  refine ⟨fun k => match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4,
    fun k => by fin_cases k <;> assumption,
    fun i j h => by
      fin_cases i <;> fin_cases j <;> dsimp only at h <;>
        first | rfl | exact absurd h h10 | exact absurd h.symm h10
              | exact absurd h h20 | exact absurd h.symm h20
              | exact absurd h h21 | exact absurd h.symm h21
              | exact absurd h h30 | exact absurd h.symm h30
              | exact absurd h h31 | exact absurd h.symm h31
              | exact absurd h h32 | exact absurd h.symm h32
              | exact absurd h h40 | exact absurd h.symm h40
              | exact absurd h h41 | exact absurd h.symm h41
              | exact absurd h h42 | exact absurd h.symm h42
              | exact absurd h h43 | exact absurd h.symm h43⟩

private lemma caseA_solve {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (h12 : (mkL3 L).card ≤ 12)
    {A1 A2 : Block13} (hA1 : A1 ∈ mkL4 L) (hA2 : A2 ∈ mkL4 L) (hdisjA : Disjoint A1 A2) :
    ∃ col : Block13 → Fin 8,
      ∀ a ∈ mkL3 L, ∀ b ∈ mkL3 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
  classical
  have hL3_part : mkL3 L = mkL4 L ∪ mkT3 L := by
    ext b; simp only [mkL3, mkL4, mkT3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, h3⟩; have h4 := hb4 b hbL; by_cases h : b.card = 4
      · exact Or.inl ⟨hbL, h⟩
      · exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj43 : Disjoint (mkL4 L) (mkT3 L) := Finset.disjoint_left.mpr fun b h4 h3 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hT3_le5 : (mkT3 L).card ≤ 5 := by
    rw [hL3_part, card_union_of_disjoint hdisj43, hn4] at h12; omega
  have hA12 : A1 ≠ A2 := fun h => by
    subst h; have h4 := (mem_filter.mp hA1).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
    exact Finset.disjoint_left.mp hdisjA hx hx
  let Bs := ((mkL4 L).erase A1).erase A2
  have hBs_sub : Bs ⊆ mkL4 L := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have hA1n : A1 ∉ Bs := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hA2n : A2 ∉ Bs := fun h => (mem_erase.mp h).1 rfl
  have hBs_card : Bs.card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hA12.symm, hA2⟩), card_erase_of_mem hA1, hn4]
  obtain ⟨b, hb_mem, hb_inj⟩ := fin5_card_eq Bs hBs_card
  have hBs_im : Bs = Finset.univ.image b := (eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun k _ => hb_mem k)
    (by rw [card_image_of_injective _ hb_inj, card_univ, Fintype.card_fin, hBs_card])).symm
  have hL4_cases : ∀ x ∈ mkL4 L, x = A1 ∨ x = A2 ∨ ∃ k : Fin 5, x = b k := fun x hx => by
    by_cases h1 : x = A1; exact Or.inl h1
    by_cases h2 : x = A2; exact Or.inr (Or.inl h2)
    have hxBs : x ∈ Bs := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp (hBs_im ▸ hxBs)
    exact Or.inr (Or.inr ⟨k, rfl⟩)
  have h3_ne_4 : ∀ t ∈ mkT3 L, ∀ x ∈ mkL4 L, t ≠ x := fun t ht x hx h => by
    subst h; have := (mem_filter.mp ht).2; have := (mem_filter.mp hx).2; omega
  let lift5 : Fin 5 → Fin 6 := fun k => ⟨k.1 + 1, by omega⟩
  have hlift5_inj : Function.Injective lift5 := fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp only [lift5] at this; omega)
  let av : Block13 → Finset (Fin 6) := fun t =>
    Finset.univ.filter fun j : Fin 6 =>
      if h0 : j.1 = 0 then Disjoint A1 t ∧ Disjoint A2 t
      else Disjoint (b ⟨j.1 - 1, by omega⟩) t
  have hav_0 : ∀ t, (0 : Fin 6) ∈ av t ↔ Disjoint A1 t ∧ Disjoint A2 t := fun t => by
    simp [av]
  have hav_k : ∀ t (k : Fin 5), lift5 k ∈ av t ↔ Disjoint (b k) t := fun t k => by
    have hne0 : (lift5 k).1 ≠ 0 := by dsimp only [lift5]; omega
    have hsub : (⟨(lift5 k).1 - 1, by omega⟩ : Fin 5) = k := Fin.ext (by dsimp only [lift5]; omega)
    simp only [av, mem_filter, mem_univ, true_and, dif_neg hne0, hsub]
  have hhit_from_U : ∀ U : Finset (Fin 6), ∃ BsHit : Finset Block13,
      BsHit ⊆ mkL4 L ∧ 5 - U.card ≤ BsHit.card ∧
      ∀ d ∈ BsHit, ∃ k : Fin 5, d = b k ∧ lift5 k ∉ U := fun U => by
    let K := (Finset.univ : Finset (Fin 5)).filter fun k => lift5 k ∉ U
    let Kin := (Finset.univ : Finset (Fin 5)).filter fun k => lift5 k ∈ U
    have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (p := fun k => lift5 k ∈ U)
    rw [card_univ, Fintype.card_fin] at hsp
    have hKin_le : Kin.card ≤ U.card := by
      have hsub : Kin.image lift5 ⊆ U := Finset.image_subset_iff.mpr fun k hk => (mem_filter.mp hk).2
      have hle := card_le_card hsub; rwa [card_image_of_injective _ hlift5_inj] at hle
    refine ⟨K.image b, Finset.image_subset_iff.mpr fun k _ => hBs_sub (hb_mem k), ?_, fun d hd => ?_⟩
    · rw [card_image_of_injective _ hb_inj]; change Kin.card + K.card = 5 at hsp; omega
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hd; exact ⟨k, rfl, (mem_filter.mp hk).2⟩
  let adj : Block13 → Block13 → Prop := fun u v => (u ∩ v).Nonempty
  have hsym : ∀ u v, adj u v → adj v u := fun u v h => by dsimp only [adj] at h ⊢; rwa [inter_comm]
  have hno_disj_iff : ∀ u v : Block13, ¬ Disjoint u v ↔ (u ∩ v).Nonempty := fun u v => by
    rw [Finset.not_disjoint_iff]; exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩, fun ⟨x, hx⟩ => ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩
  -- Check if a tight induced C5 exists in mkT3 L
  by_cases hC5 : ∃ t0 ∈ mkT3 L, ∃ t1 ∈ mkT3 L, ∃ t2 ∈ mkT3 L, ∃ t3 ∈ mkT3 L, ∃ t4 ∈ mkT3 L,
      t0 ≠ t1 ∧ t0 ≠ t2 ∧ t0 ≠ t3 ∧ t0 ≠ t4 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ t4 ∧ t2 ≠ t3 ∧ t2 ≠ t4 ∧ t3 ≠ t4 ∧
      adj t0 t1 ∧ adj t1 t2 ∧ adj t2 t3 ∧ adj t3 t4 ∧ adj t4 t0 ∧
      ¬ adj t0 t2 ∧ ¬ adj t0 t3 ∧ ¬ adj t1 t3 ∧ ¬ adj t1 t4 ∧ ¬ adj t2 t4 ∧
      av t0 ∪ av t1 ∪ av t2 ∪ av t3 ∪ av t4 = ∅
  · obtain ⟨t0, ht0, t1, ht1, t2, ht2, t3, ht3, t4, ht4,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      ha01, ha12, ha23, ha34, ha40, hn02, hn03, hn13, hn14, hn24, hu_emp⟩ := hC5
    let tf : Fin 5 → Block13 := fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4
    have htf_mem : ∀ i : Fin 5, tf i ∈ mkT3 L := fun i => by fin_cases i <;> assumption
    have htf_inj : Function.Injective tf := fun i j h => by
      fin_cases i <;> fin_cases j <;> dsimp only [tf] at h <;>
        first | rfl | exact absurd h h01 | exact absurd h.symm h01
              | exact absurd h h02 | exact absurd h.symm h02
              | exact absurd h h03 | exact absurd h.symm h03
              | exact absurd h h04 | exact absurd h.symm h04
              | exact absurd h h12 | exact absurd h.symm h12
              | exact absurd h h13 | exact absurd h.symm h13
              | exact absurd h h14 | exact absurd h.symm h14
              | exact absurd h h23 | exact absurd h.symm h23
              | exact absurd h h24 | exact absurd h.symm h24
              | exact absurd h h34 | exact absurd h.symm h34
    have htf_adj : ∀ i : Fin 5, (tf i ∩ tf (i + 1)).Nonempty := fun i => by
      fin_cases i <;> dsimp only [tf]
      · exact ha01
      · exact ha12
      · exact ha23
      · exact ha34
      · exact ha40
    have htf_disj : ∀ i : Fin 5, Disjoint (tf i) (tf (i + 2)) := fun i => by
      fin_cases i <;> dsimp only [tf] <;> rw [Finset.disjoint_iff_inter_eq_empty] <;> rw [← Finset.not_nonempty_iff_eq_empty]
      · exact hn02
      · exact hn13
      · exact hn24
      · exact fun h => hn03 (by dsimp only [adj]; rwa [inter_comm])
      · exact fun h => hn14 (by dsimp only [adj]; rwa [inter_comm])
    have hBs_hit_tf : ∀ d ∈ Bs, ∀ i : Fin 5, (d ∩ tf i).Nonempty := fun d hd i => by
      obtain ⟨k, _, rfl⟩ := mem_image.mp (hBs_im ▸ hd)
      rw [← hno_disj_iff, ← hav_k]
      intro hmem
      have hU : lift5 k ∈ av t0 ∪ av t1 ∪ av t2 ∪ av t3 ∪ av t4 := by
        fin_cases i <;> dsimp only [tf] at hmem
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hmem)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hmem))
        · exact mem_union_left _ (mem_union_right _ hmem)
        · exact mem_union_right _ hmem
      rw [hu_emp] at hU; exact notMem_empty _ hU
    obtain ⟨B1, hB1, B2, hB2, hB12, hdisjB⟩ :=
      E19H44H2R1CaseA.caseA_C5_exists_disj hlin hBs_sub hBs_card htf_mem htf_inj htf_adj htf_disj hBs_hit_tf
    have hrem3 : ((Bs.erase B1).erase B2).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hB12.symm, hB2⟩), card_erase_of_mem hB1, hBs_card]
    obtain ⟨B3, B4, B5, h34B, h35B, h45B, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
    have hB3Bs : B3 ∈ Bs := (mem_erase.mp (mem_erase.mp (hrem_eq.symm ▸ by simp : B3 ∈ (Bs.erase B1).erase B2)).2).2
    have hB4Bs : B4 ∈ Bs := (mem_erase.mp (mem_erase.mp (hrem_eq.symm ▸ by simp : B4 ∈ (Bs.erase B1).erase B2)).2).2
    have hB5Bs : B5 ∈ Bs := (mem_erase.mp (mem_erase.mp (hrem_eq.symm ▸ by simp : B5 ∈ (Bs.erase B1).erase B2)).2).2
    have hB3_n1 : B3 ≠ B1 := (mem_erase.mp (mem_erase.mp (hrem_eq.symm ▸ by simp : B3 ∈ (Bs.erase B1).erase B2)).2).1
    have hB3_n2 : B3 ≠ B2 := (mem_erase.mp (hrem_eq.symm ▸ by simp : B3 ∈ (Bs.erase B1).erase B2)).1
    have hB4_n1 : B4 ≠ B1 := (mem_erase.mp (mem_erase.mp (hrem_eq.symm ▸ by simp : B4 ∈ (Bs.erase B1).erase B2)).2).1
    have hB4_n2 : B4 ≠ B2 := (mem_erase.mp (hrem_eq.symm ▸ by simp : B4 ∈ (Bs.erase B1).erase B2)).1
    have hB5_n1 : B5 ≠ B1 := (mem_erase.mp (mem_erase.mp (hrem_eq.symm ▸ by simp : B5 ∈ (Bs.erase B1).erase B2)).2).1
    have hB5_n2 : B5 ≠ B2 := (mem_erase.mp (hrem_eq.symm ▸ by simp : B5 ∈ (Bs.erase B1).erase B2)).1
    have hBs_cases : ∀ x ∈ Bs, x = B1 ∨ x = B2 ∨ x = B3 ∨ x = B4 ∨ x = B5 := fun x hx => by
      by_cases h1 : x = B1; exact Or.inl h1
      by_cases h2 : x = B2; exact Or.inr (Or.inl h2)
      have hx3 : x ∈ ({B3, B4, B5} : Finset Block13) := hrem_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩
      simp only [mem_insert, mem_singleton] at hx3
      rcases hx3 with rfl|rfl|rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hT3_eq : mkT3 L = Finset.univ.image tf := (eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ => htf_mem i)
      (by rw [card_image_of_injective _ htf_inj, card_univ, Fintype.card_fin]; exact hT3_le5)).symm
    let col : Block13 → Fin 8 := fun x =>
      if x = A1 ∨ x = A2 then 0
      else if x = B1 ∨ x = B2 then 1
      else if x = B3 then 2
      else if x = B4 then 3
      else if x = B5 then 4
      else if x = t0 ∨ x = t2 then 5
      else if x = t1 ∨ x = t3 then 6
      else 7
    have hB_nA : ∀ x ∈ Bs, ¬ (x = A1 ∨ x = A2) := fun x hx h => by rcases h with rfl|rfl; exact hA1n hx; exact hA2n hx
    have h4_val : ∀ z ∈ mkL4 L,
        (z = A1 ∨ z = A2) ∧ col z = 0 ∨
        (z = B1 ∨ z = B2) ∧ col z = 1 ∨
        z = B3 ∧ col z = 2 ∨
        z = B4 ∧ col z = 3 ∨
        z = B5 ∧ col z = 4 := fun z hz => by
      by_cases h1 : z = A1 ∨ z = A2
      · exact Or.inl ⟨h1, by simp only [col, if_pos h1]⟩
      · have hzBs : z ∈ Bs := mem_erase.mpr ⟨fun h => h1 (Or.inr h), mem_erase.mpr ⟨fun h => h1 (Or.inl h), hz⟩⟩
        rcases hBs_cases z hzBs with hz'|hz'|hz'|hz'|hz'
        · exact Or.inr (Or.inl ⟨Or.inl hz', by rw [hz']; simp only [col, if_neg (hB_nA B1 hB1), true_or, ↓reduceIte]⟩)
        · exact Or.inr (Or.inl ⟨Or.inr hz', by rw [hz']; simp only [col, if_neg (hB_nA B2 hB2), or_true, ↓reduceIte]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hz', by rw [hz']; simp only [col, if_neg (hB_nA B3 hB3Bs), if_neg (show ¬(B3 = B1 ∨ B3 = B2) from fun h => h.elim hB3_n1 hB3_n2), ↓reduceIte]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz', by rw [hz']; simp only [col, if_neg (hB_nA B4 hB4Bs), if_neg (show ¬(B4 = B1 ∨ B4 = B2) from fun h => h.elim hB4_n1 hB4_n2), if_neg h34B.symm, ↓reduceIte]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hz', by rw [hz']; simp only [col, if_neg (hB_nA B5 hB5Bs), if_neg (show ¬(B5 = B1 ∨ B5 = B2) from fun h => h.elim hB5_n1 hB5_n2), if_neg h35B.symm, if_neg h45B.symm, ↓reduceIte]⟩)))
    have hcol4_le4 : ∀ x ∈ mkL4 L, (col x).1 ≤ 4 := fun x hx => by
      rcases h4_val x hx with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> rw [hc] <;> omega
    have hcol3_ge5 : ∀ t ∈ mkT3 L, 5 ≤ (col t).1 := fun t ht => by
      have hnA : ¬ (t = A1 ∨ t = A2) := fun h => h.elim (h3_ne_4 t ht A1 hA1) (h3_ne_4 t ht A2 hA2)
      have hnB12 : ¬ (t = B1 ∨ t = B2) := fun h => h.elim (h3_ne_4 t ht B1 (hBs_sub hB1)) (h3_ne_4 t ht B2 (hBs_sub hB2))
      simp only [col, if_neg hnA, if_neg hnB12, if_neg (h3_ne_4 t ht B3 (hBs_sub hB3Bs)),
        if_neg (h3_ne_4 t ht B4 (hBs_sub hB4Bs)), if_neg (h3_ne_4 t ht B5 (hBs_sub hB5Bs))]
      split_ifs <;> omega
    refine ⟨col, fun x hx y hy hxy hi => ?_⟩
    rw [hL3_part] at hx hy
    rcases mem_union.mp hx with hx4 | hx3 <;> rcases mem_union.mp hy with hy4 | hy3
    · rcases h4_val x hx4 with ⟨hxA, hcx⟩ | ⟨hxB, hcx⟩ | ⟨rfl, hcx⟩ | ⟨rfl, hcx⟩ | ⟨rfl, hcx⟩ <;>
      rcases h4_val y hy4 with ⟨hyA, hcy⟩ | ⟨hyB, hcy⟩ | ⟨rfl, hcy⟩ | ⟨rfl, hcy⟩ | ⟨rfl, hcy⟩ <;>
        try (rw [hcx, hcy]; intro h; have := congrArg Fin.val h; omega)
      · rcases hxA with rfl|rfl <;> rcases hyA with rfl|rfl
        · exact absurd rfl hxy
        · obtain ⟨w, hw⟩ := hi; exact absurd (mem_inter.mp hw).2 (Finset.disjoint_left.mp hdisjA (mem_inter.mp hw).1)
        · obtain ⟨w, hw⟩ := hi; exact absurd (mem_inter.mp hw).1 (Finset.disjoint_left.mp hdisjA (mem_inter.mp hw).2)
        · exact absurd rfl hxy
      · rcases hxB with rfl|rfl <;> rcases hyB with rfl|rfl
        · exact absurd rfl hxy
        · obtain ⟨w, hw⟩ := hi; exact absurd (mem_inter.mp hw).2 (Finset.disjoint_left.mp hdisjB (mem_inter.mp hw).1)
        · obtain ⟨w, hw⟩ := hi; exact absurd (mem_inter.mp hw).1 (Finset.disjoint_left.mp hdisjB (mem_inter.mp hw).2)
        · exact absurd rfl hxy
      · exact absurd rfl hxy
      · exact absurd rfl hxy
      · exact absurd rfl hxy
    · intro h; have h1 := hcol4_le4 x hx4; have h2 := hcol3_ge5 y hy3; rw [h] at h1; omega
    · intro h; have h1 := hcol3_ge5 x hx3; have h2 := hcol4_le4 y hy4; rw [h] at h1; omega
    · have h3_val : ∀ t ∈ mkT3 L,
          (t = t0 ∨ t = t2) ∧ col t = 5 ∨
          (t = t1 ∨ t = t3) ∧ col t = 6 ∨
          t = t4 ∧ col t = 7 := fun t ht => by
        have hcol_t : ∀ s ∈ mkT3 L, col s = if s = t0 ∨ s = t2 then 5 else if s = t1 ∨ s = t3 then 6 else 7 := fun s hs => by
          have hnA : ¬ (s = A1 ∨ s = A2) := fun h => h.elim (h3_ne_4 s hs A1 hA1) (h3_ne_4 s hs A2 hA2)
          have hnB12 : ¬ (s = B1 ∨ s = B2) := fun h => h.elim (h3_ne_4 s hs B1 (hBs_sub hB1)) (h3_ne_4 s hs B2 (hBs_sub hB2))
          simp only [col, if_neg hnA, if_neg hnB12, if_neg (h3_ne_4 s hs B3 (hBs_sub hB3Bs)),
            if_neg (h3_ne_4 s hs B4 (hBs_sub hB4Bs)), if_neg (h3_ne_4 s hs B5 (hBs_sub hB5Bs))]
        obtain ⟨i, _, hi_eq⟩ := mem_image.mp (hT3_eq ▸ ht)
        rw [hcol_t t ht, ← hi_eq]
        fin_cases i <;> dsimp only [tf]
        · exact Or.inl ⟨Or.inl rfl, if_pos (Or.inl rfl)⟩
        · exact Or.inr (Or.inl ⟨Or.inl rfl, by rw [if_neg (show ¬(t1 = t0 ∨ t1 = t2) from fun h => h.elim h01.symm h12), if_pos (Or.inl rfl)]⟩)
        · exact Or.inl ⟨Or.inr rfl, if_pos (Or.inr rfl)⟩
        · exact Or.inr (Or.inl ⟨Or.inr rfl, by rw [if_neg (show ¬(t3 = t0 ∨ t3 = t2) from fun h => h.elim h03.symm h23.symm), if_pos (Or.inr rfl)]⟩)
        · exact Or.inr (Or.inr ⟨rfl, by rw [if_neg (show ¬(t4 = t0 ∨ t4 = t2) from fun h => h.elim h04.symm h24.symm), if_neg (show ¬(t4 = t1 ∨ t4 = t3) from fun h => h.elim h14.symm h34.symm)]⟩)
      rcases h3_val x hx3 with ⟨hx5, hcx⟩ | ⟨hx6, hcx⟩ | ⟨rfl, hcx⟩ <;>
      rcases h3_val y hy3 with ⟨hy5, hcy⟩ | ⟨hy6, hcy⟩ | ⟨rfl, hcy⟩ <;>
        try (rw [hcx, hcy]; intro h; have := congrArg Fin.val h; omega)
      · rcases hx5 with rfl|rfl <;> rcases hy5 with rfl|rfl
        · exact absurd rfl hxy
        · exact absurd hi hn02
        · exact absurd (by dsimp only [adj]; rwa [inter_comm]) hn02
        · exact absurd rfl hxy
      · rcases hx6 with rfl|rfl <;> rcases hy6 with rfl|rfl
        · exact absurd rfl hxy
        · exact absurd hi hn13
        · exact absurd (by dsimp only [adj]; rwa [inter_comm]) hn13
        · exact absurd rfl hxy
      · exact absurd rfl hxy
  · -- No tight C5: apply twofree_col_le5!
    have hnoK3 : ∀ t1 ∈ mkT3 L, ∀ t2 ∈ mkT3 L, ∀ t3 ∈ mkT3 L, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
        adj t1 t2 → adj t1 t3 → adj t2 t3 → (av t1 ∪ av t2 ∪ av t3).Nonempty := by
      intro t1 ht1 t2 ht2 t3 ht3 h12 h13 h23 hi12 hi13 hi23
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0n : ∀ t, av t ⊆ av t1 ∪ av t2 ∪ av t3 → (A1 ∩ t).Nonempty ∨ (A2 ∩ t).Nonempty := fun t hsub => by
        have hn0 : (0 : Fin 6) ∉ av t := fun h => by have := hsub h; rw [hne] at this; exact notMem_empty _ this
        rw [hav_0] at hn0
        by_cases h1 : Disjoint A1 t
        · exact Or.inr ((hno_disj_iff A2 t).mp fun h2 => hn0 ⟨h1, h2⟩)
        · exact Or.inl ((hno_disj_iff A1 t).mp h1)
      have hBs_hit : ∀ d ∈ Bs, (d ∩ t1).Nonempty ∧ (d ∩ t2).Nonempty ∧ (d ∩ t3).Nonempty := fun d hd => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hBs_im ▸ hd)
        have hnk : ∀ t, av t ⊆ av t1 ∪ av t2 ∪ av t3 → (b k ∩ t).Nonempty := fun t hsub =>
          (hno_disj_iff (b k) t).mp (fun hd' => by
            have := hsub ((hav_k t k).mpr hd'); rw [hne] at this; exact notMem_empty _ this)
        exact ⟨hnk t1 (Subset.trans subset_union_left subset_union_left),
               hnk t2 (Subset.trans subset_union_right subset_union_left),
               hnk t3 subset_union_right⟩
      exact E19H44H2R1CaseA.caseA_noTightK3 hlin hA1 hA2 hdisjA hBs_sub hBs_card hA1n hA2n
        ht1 ht2 ht3 h12 h13 h23 hi12 hi13 hi23 hBs_hit
        ⟨h0n t1 (Subset.trans subset_union_left subset_union_left),
         h0n t2 (Subset.trans subset_union_right subset_union_left),
         h0n t3 subset_union_right⟩
    have hnoK4 : ∀ t1 ∈ mkT3 L, ∀ t2 ∈ mkT3 L, ∀ t3 ∈ mkT3 L, ∀ t4 ∈ mkT3 L,
        t1 ≠ t2 → t1 ≠ t3 → t1 ≠ t4 → t2 ≠ t3 → t2 ≠ t4 → t3 ≠ t4 →
        adj t1 t2 → adj t1 t3 → adj t1 t4 → adj t2 t3 → adj t2 t4 → adj t3 t4 →
        2 ≤ (av t1 ∪ av t2 ∪ av t3 ∪ av t4).card := by
      intro t1 ht1 t2 ht2 t3 ht3 t4 ht4 h12 h13 h14 h23 h24 h34 hi12 hi13 hi14 hi23 hi24 hi34
      by_contra hlt
      let U := av t1 ∪ av t2 ∪ av t3 ∪ av t4
      have hUlt : U.card < 2 := by change (av t1 ∪ av t2 ∪ av t3 ∪ av t4).card < 2; omega
      obtain ⟨BsHit, hsub4, hc4, hmem_k⟩ := hhit_from_U U
      exact E19H44H2R1CaseA.caseA_noK4_U1 hlin hsub4 (by omega) ht1 ht2 ht3 ht4 h12 h13 h14 h23 h24 h34
        hi12 hi13 hi14 hi23 hi24 hi34 fun d hd => by
          obtain ⟨k, rfl, hkn⟩ := hmem_k d hd
          refine ⟨(hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_left _ (mem_union_left _ ((hav_k t1 k).mpr h)))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_left _ (mem_union_right _ ((hav_k t2 k).mpr h)))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_right _ ((hav_k t3 k).mpr h))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_right _ ((hav_k t4 k).mpr h))⟩
    have hnoC5 : ∀ a ∈ mkT3 L, ∀ b' ∈ mkT3 L, ∀ c ∈ mkT3 L, ∀ d ∈ mkT3 L, ∀ e ∈ mkT3 L,
        a ≠ b' → a ≠ c → a ≠ d → a ≠ e → b' ≠ c → b' ≠ d → b' ≠ e → c ≠ d → c ≠ e → d ≠ e →
        adj a b' → adj b' c → adj c d → adj d e → adj e a →
        ¬ adj a c → ¬ adj a d → ¬ adj b' d → ¬ adj b' e → ¬ adj c e →
        (av a ∪ av b' ∪ av c ∪ av d ∪ av e).Nonempty := by
      intro a ha b' hb' c hc d hd e he h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12' h13 h14 h15 h16 h17 h18 h19 h20
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hC5 ⟨a, ha, b', hb', c, hc, d, hd, e, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12', h13, h14, h15, h16, h17, h18, h19, h20, hne⟩
    have hnoO1 : ∀ v0 ∈ mkT3 L, ∀ v1 ∈ mkT3 L, ∀ v2 ∈ mkT3 L, ∀ v3 ∈ mkT3 L, ∀ v4 ∈ mkT3 L,
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 → v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
        adj v0 v1 → adj v0 v2 → adj v0 v3 → adj v0 v4 → adj v1 v2 → adj v1 v4 → adj v2 v3 →
        ¬ adj v3 v4 → ¬ adj v1 v3 → ¬ adj v2 v4 →
        av v0 = ∅ → av v3 = ∅ → av v4 = ∅ → ∀ c : Fin 6, av v1 = {c} → av v2 = {c} → False := by
      intro v0 hv0 v1 hv1 v2 hv2 v3 hv3 v4 hv4 h01 h02 h03 h04 h12' h13 h14 h23 h24 h34
        hi01 hi02 hi03 hi04 hi12 hi14 hi23 hn34 hn13 hn24 ha0 ha3 ha4 c ha1 ha2
      obtain ⟨BsHit, hsub4, hc4, hmem_k⟩ := hhit_from_U ({c} : Finset (Fin 6))
      rw [card_singleton] at hc4
      exact E19H44H2R1CaseA.caseA_noO1 hlin hsub4 (by omega) hv0 hv1 hv2 hv3 hv4
        h01 h02 h03 h04 h12' h13 h14 h23 h24 h34 hi01 hi02 hi03 hi04 hi12 hi14 hi23
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn34))
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn13))
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn24))
        fun d hd => by
          obtain ⟨k, rfl, hkn⟩ := hmem_k d hd
          refine ⟨(hno_disj_iff _ _).mp fun h => by have := (hav_k v0 k).mpr h; rw [ha0] at this; exact notMem_empty _ this,
                  (hno_disj_iff _ _).mp fun h => hkn (by have := (hav_k v1 k).mpr h; rwa [ha1] at this),
                  (hno_disj_iff _ _).mp fun h => hkn (by have := (hav_k v2 k).mpr h; rwa [ha2] at this),
                  (hno_disj_iff _ _).mp fun h => by have := (hav_k v3 k).mpr h; rw [ha3] at this; exact notMem_empty _ this,
                  (hno_disj_iff _ _).mp fun h => by have := (hav_k v4 k).mpr h; rw [ha4] at this; exact notMem_empty _ this⟩
    have hnoO2 : ∀ t1 ∈ mkT3 L, ∀ t2 ∈ mkT3 L, ∀ t3 ∈ mkT3 L, ∀ t4 ∈ mkT3 L, ∀ t5 ∈ mkT3 L,
        t1 ≠ t2 → t1 ≠ t3 → t1 ≠ t4 → t1 ≠ t5 → t2 ≠ t3 → t2 ≠ t4 → t2 ≠ t5 → t3 ≠ t4 → t3 ≠ t5 → t4 ≠ t5 →
        adj t1 t2 → adj t1 t3 → adj t1 t4 → adj t2 t3 → adj t2 t4 → adj t3 t4 →
        adj t5 t2 → adj t5 t3 → adj t5 t4 →
        3 ≤ (av t1 ∪ av t2 ∪ av t3 ∪ av t4 ∪ av t5).card := by
      intro t1 ht1 t2 ht2 t3 ht3 t4 ht4 t5 ht5 h12' h13 h14 h15 h23 h24 h25 h34 h35 h45
        hi12 hi13 hi14 hi23 hi24 hi34 hi52 hi53 hi54
      by_contra hlt
      let U := av t1 ∪ av t2 ∪ av t3 ∪ av t4 ∪ av t5
      have hUlt : U.card < 3 := by change (av t1 ∪ av t2 ∪ av t3 ∪ av t4 ∪ av t5).card < 3; omega
      obtain ⟨BsHit, hsub3, hc3, hmem_k⟩ := hhit_from_U U
      exact E19H44H2R1CaseA.caseA_noO2 hlin hsub3 (by omega) ht1 ht2 ht3 ht4 ht5
        h12' h13 h14 h15 h23 h24 h25 h34 h35 h45 hi12 hi13 hi14 hi23 hi24 hi34 hi52 hi53 hi54
        fun d hd => by
          obtain ⟨k, rfl, hkn⟩ := hmem_k d hd
          refine ⟨(hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ ((hav_k t1 k).mpr h))))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ((hav_k t2 k).mpr h))))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_left _ (mem_union_right _ ((hav_k t3 k).mpr h)))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_left _ (mem_union_right _ ((hav_k t4 k).mpr h))),
                  (hno_disj_iff _ _).mp fun h => hkn (mem_union_right _ ((hav_k t5 k).mpr h))⟩
    obtain ⟨c3, hc3_rng, hc3_prop⟩ := E19H44H2R1Leaf3.twofree_col_le5 (mkT3 L) adj av hsym hT3_le5 hnoK3 hnoK4 hnoC5 hnoO1 hnoO2
    let col : Block13 → Fin 8 := fun x =>
      if x = A1 ∨ x = A2 then 0
      else if x = b 0 then 1
      else if x = b 1 then 2
      else if x = b 2 then 3
      else if x = b 3 then 4
      else if x = b 4 then 5
      else c3 x
    have hcol_A : col A1 = 0 ∧ col A2 = 0 := ⟨by simp [col], by simp [col]⟩
    have hcol_b : ∀ k : Fin 5, col (b k) = ⟨k.1 + 1, by omega⟩ := fun k => by
      have hnA : ¬ (b k = A1 ∨ b k = A2) := fun h => by rcases h with h|h; exact hA1n (h ▸ hb_mem k); exact hA2n (h ▸ hb_mem k)
      fin_cases k <;> simp only [col, if_neg hnA]
      · simp
      · simp [show b 1 ≠ b 0 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 1 = 0 at this; omega]
      · simp [show b 2 ≠ b 0 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 2 = 0 at this; omega,
              show b 2 ≠ b 1 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 2 = 1 at this; omega]
      · simp [show b 3 ≠ b 0 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 3 = 0 at this; omega,
              show b 3 ≠ b 1 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 3 = 1 at this; omega,
              show b 3 ≠ b 2 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 3 = 2 at this; omega]
      · simp [show b 4 ≠ b 0 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 4 = 0 at this; omega,
              show b 4 ≠ b 1 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 4 = 1 at this; omega,
              show b 4 ≠ b 2 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 4 = 2 at this; omega,
              show b 4 ≠ b 3 from fun h => by have := hb_inj h; have := congrArg Fin.val this; change 4 = 3 at this; omega]
    have hcol_3 : ∀ t ∈ mkT3 L, col t = c3 t := fun t ht => by
      have hnA : ¬ (t = A1 ∨ t = A2) := fun h => h.elim (h3_ne_4 t ht A1 hA1) (h3_ne_4 t ht A2 hA2)
      simp only [col, if_neg hnA,
        if_neg (h3_ne_4 t ht (b 0) (hBs_sub (hb_mem 0))), if_neg (h3_ne_4 t ht (b 1) (hBs_sub (hb_mem 1))),
        if_neg (h3_ne_4 t ht (b 2) (hBs_sub (hb_mem 2))), if_neg (h3_ne_4 t ht (b 3) (hBs_sub (hb_mem 3))),
        if_neg (h3_ne_4 t ht (b 4) (hBs_sub (hb_mem 4)))]
    have h43 : ∀ x ∈ mkL4 L, ∀ t ∈ mkT3 L, (x ∩ t).Nonempty → col x ≠ col t := fun x hx t ht hxt => by
      rw [hcol_3 t ht]
      rcases hc3_rng t ht with hc6 | hc7 | ⟨c, hcav, hcc⟩
      · rw [hc6]; rcases hL4_cases x hx with rfl | rfl | ⟨k, rfl⟩
        · rw [hcol_A.1]; intro h; have := congrArg Fin.val h; change 0 = 6 at this; omega
        · rw [hcol_A.2]; intro h; have := congrArg Fin.val h; change 0 = 6 at this; omega
        · rw [hcol_b k]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hc7]; rcases hL4_cases x hx with rfl | rfl | ⟨k, rfl⟩
        · rw [hcol_A.1]; intro h; have := congrArg Fin.val h; change 0 = 7 at this; omega
        · rw [hcol_A.2]; intro h; have := congrArg Fin.val h; change 0 = 7 at this; omega
        · rw [hcol_b k]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hcc]; rcases hL4_cases x hx with rfl | rfl | ⟨k, rfl⟩
        · rw [hcol_A.1]; intro h
          have hc0 : c = 0 := Fin.ext (by have := congrArg Fin.val h; change 0 = c.1 at this; omega)
          have hdisj := ((hav_0 t).mp (hc0 ▸ hcav)).1
          obtain ⟨w, hw⟩ := hxt; exact Finset.disjoint_left.mp hdisj (mem_inter.mp hw).1 (mem_inter.mp hw).2
        · rw [hcol_A.2]; intro h
          have hc0 : c = 0 := Fin.ext (by have := congrArg Fin.val h; change 0 = c.1 at this; omega)
          have hdisj := ((hav_0 t).mp (hc0 ▸ hcav)).2
          obtain ⟨w, hw⟩ := hxt; exact Finset.disjoint_left.mp hdisj (mem_inter.mp hw).1 (mem_inter.mp hw).2
        · rw [hcol_b k]; intro h
          have hck : c = lift5 k := Fin.ext (by have := congrArg Fin.val h; change k.1 + 1 = c.1 at this; dsimp only [lift5]; omega)
          have hdisj := (hav_k t k).mp (hck ▸ hcav)
          obtain ⟨w, hw⟩ := hxt; exact Finset.disjoint_left.mp hdisj (mem_inter.mp hw).1 (mem_inter.mp hw).2
    refine ⟨col, fun x hx y hy hxy hi => ?_⟩
    rw [hL3_part] at hx hy
    rcases mem_union.mp hx with hx4 | hx3 <;> rcases mem_union.mp hy with hy4 | hy3
    · rcases hL4_cases x hx4 with rfl | rfl | ⟨k1, rfl⟩ <;> rcases hL4_cases y hy4 with rfl | rfl | ⟨k2, rfl⟩
      · exact absurd rfl hxy
      · obtain ⟨w, hw⟩ := hi; exact absurd (mem_inter.mp hw).2 (Finset.disjoint_left.mp hdisjA (mem_inter.mp hw).1)
      · rw [hcol_A.1, hcol_b k2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · obtain ⟨w, hw⟩ := hi; exact absurd (mem_inter.mp hw).1 (Finset.disjoint_left.mp hdisjA (mem_inter.mp hw).2)
      · exact absurd rfl hxy
      · rw [hcol_A.2, hcol_b k2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hcol_b k1, hcol_A.1]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hcol_b k1, hcol_A.2]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · rw [hcol_b k1, hcol_b k2]; intro h; exact hxy (congrArg b (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · exact h43 x hx4 y hy3 hi
    · exact (h43 y hy4 x hx3 (inter_comm x y ▸ hi)).symm
    · rw [hcol_3 x hx3, hcol_3 y hy3]; exact hc3_prop x hx3 y hy3 hxy hi

end E19H44H2R1Leaf3Main

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro L L3 hsize hlin hcov _h10 h12 hb4 hn4 _hno34 _hk7 hP_le2 hk4_ne1 _hno7
  have hcol : ∃ col : Finset (Fin 13) → Fin 8,
      ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
    by_cases hdisj : ∃ A1 ∈ L.filter (fun b => b.card = 4), ∃ A2 ∈ L.filter (fun b => b.card = 4), Disjoint A1 A2
    · obtain ⟨A1, hA1, A2, hA2, hdisjA⟩ := hdisj
      exact E19H44H2R1Leaf3Main.caseA_solve hlin hb4 hn4 h12 hA1 hA2 hdisjA
    · have hnodisj : ∀ a ∈ L.filter (fun b => b.card = 4), ∀ b ∈ L.filter (fun b => b.card = 4), (a ∩ b).Nonempty := by
        intro a ha b hb
        by_contra hne
        exact hdisj ⟨a, ha, b, hb, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)⟩
      by_cases hk4_0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card = 0
      · exact E19H44H2R1CaseC.caseC_solve hlin hb4 hn4 h12 hnodisj hP_le2 hk4_0
          (E19H44H2R1Leaf3.deg4_le4 L hsize hlin hcov hb4)
          (E19H44H2R1Leaf3.deg4_id_nodisj L hsize hlin hcov hb4 hn4 hnodisj)
          (fun S R C hRs hCs hle h1 h2 h3 => E19H44H2R1Leaf3.rc_bicol_of_le5 S.card hle S R C hRs hCs rfl h1 h2 h3)
          (fun S R C => E19H44H2R1Leaf3.rc_bicol_forced_false S R C)
      · exact E19H44H2R1CaseBC.caseB_solve hlin hb4 hn4 h12 hnodisj
          (by change 2 ≤ (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card; omega)
          (fun S R C hRs hCs hle h1 h2 h3 => E19H44H2R1Leaf3.rc_bicol_of_le5 S.card hle S R C hRs hCs rfl h1 h2 h3)
  obtain ⟨col, hcol_ok⟩ := hcol
  exact ⟨fun A => col A.1, fun A B hAB hi => hcol_ok A.1 A.2 B.1 B.2 (fun h => hAB (Subtype.ext h)) hi⟩

end
