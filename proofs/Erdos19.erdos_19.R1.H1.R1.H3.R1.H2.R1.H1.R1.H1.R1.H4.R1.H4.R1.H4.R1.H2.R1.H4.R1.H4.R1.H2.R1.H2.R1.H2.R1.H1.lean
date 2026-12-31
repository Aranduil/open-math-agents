import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-! Leaf 2: `|P| ≤ 2, k4 = 1 → ∃ 7-coloring` of `L_3`. -/

section
open Finset
open scoped Classical
open E19H44Core

namespace E19H44H2R1Leaf2

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

/- Part 1: Pure Finset `{miss, 6}`-coloring lemma for `|S| ≤ 5`. -/

private def HasSFK3 {α : Type*} [DecidableEq α] (S : Finset α) (adj : α → α → Prop)
    (miss : α → Fin 4) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    adj a b ∧ adj a c ∧ adj b c ∧ miss a = miss b ∧ miss b = miss c

private def Has2FK4 {α : Type*} [DecidableEq α] (S : Finset α) (adj : α → α → Prop)
    (miss : α → Fin 4) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d ∧
    miss a = miss b ∧ miss c = miss d

private def HasSFC5 {α : Type*} [DecidableEq α] (S : Finset α) (adj : α → α → Prop)
    (miss : α → Fin 4) : Prop :=
  S.card = 5 ∧ (∀ u ∈ S, ∀ v ∈ S, miss u = miss v) ∧
    (∀ u ∈ S, (S.filter fun v => v ≠ u ∧ adj u v).card = 2)

private def Has2FApex {α : Type*} [DecidableEq α] (S : Finset α) (adj : α → α → Prop)
    (miss : α → Fin 4) : Prop :=
  ∃ b ∈ S, ∃ a ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    miss a = miss b ∧ miss c = miss b ∧ miss d = miss e ∧ miss d ≠ miss b ∧
    adj a b ∧ adj c b ∧ ¬ adj a c ∧ adj d b ∧ adj e b ∧ adj d e ∧
    adj a d ∧ adj c e

private def M6Colorable {α : Type*} [DecidableEq α] (S : Finset α) (adj : α → α → Prop)
    (miss : α → Fin 4) : Prop :=
  ∃ I ⊆ S,
    (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) ∧
    (∀ u ∈ S \ I, ∀ v ∈ S \ I, u ≠ v → adj u v → miss u ≠ miss v)

private lemma m6_of_erase_sf_isolated {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (hsym : ∀ u v, adj u v → adj v u)
    (miss : α → Fin 4) (u : α) (hu : u ∈ S)
    (hiso : ∀ v ∈ S, v ≠ u → adj u v → miss u ≠ miss v)
    (hrec : M6Colorable (S.erase u) adj miss) :
    M6Colorable S adj miss := by
  obtain ⟨I, hIsub, hIind, hrem⟩ := hrec
  refine ⟨I, hIsub.trans (erase_subset u S), hIind, ?_⟩
  intro x hx y hy hxy hadj
  obtain ⟨hxS, hxI⟩ := mem_sdiff.mp hx
  obtain ⟨hyS, hyI⟩ := mem_sdiff.mp hy
  by_cases hxu : x = u
  · subst hxu; exact hiso y hyS hxy.symm hadj
  · by_cases hyu : y = u
    · subst hyu; exact (hiso x hxS hxu (hsym _ _ hadj)).symm
    · exact hrem x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, hxS⟩, hxI⟩)
        y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyu, hyS⟩, hyI⟩) hxy hadj

private lemma m6_of_card_le_4 {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, n ≤ 4 → ∀ (S : Finset α) (adj : α → α → Prop)
      (_hsym : ∀ u v, adj u v → adj v u) (miss : α → Fin 4),
      S.card = n → ¬ HasSFK3 S adj miss → ¬ Has2FK4 S adj miss → M6Colorable S adj miss := by
  intro n
  induction n with
  | zero =>
    intro _ S adj _ miss hcard _ _
    have hSe : S = ∅ := card_eq_zero.mp hcard
    subst hSe
    exact ⟨∅, Subset.rfl, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
  | succ k ih =>
    intro hk4 S adj hsym miss hcard hno3 hno4
    by_cases hex : ∃ u ∈ S, ∀ v ∈ S, v ≠ u → adj u v → miss u ≠ miss v
    · obtain ⟨u, hu, hiso⟩ := hex
      refine m6_of_erase_sf_isolated S adj hsym miss u hu hiso (ih (by omega) (S.erase u) adj hsym miss
        (by rw [card_erase_of_mem hu, hcard]; omega) ?_ ?_)
      · rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact hno3 ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, c, (mem_erase.mp hc).2,
          h1, h2, h3, h4, h5, h6, h7, h8⟩
      · rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
        exact hno4 ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, c, (mem_erase.mp hc).2,
          d, (mem_erase.mp hd).2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    · have hsf_nbr : ∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ adj u v ∧ miss u = miss v := fun u hu => by
        by_contra hno; apply hex; refine ⟨u, hu, fun v hv hvu hadj hm => hno ⟨v, hv, hvu, hadj, hm⟩⟩
      have hk3 : k ≤ 3 := by omega
      interval_cases k
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
        obtain ⟨v, hv, hva, _, _⟩ := hsf_nbr a (mem_singleton_self a)
        exact absurd (mem_singleton.mp hv) hva
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        refine ⟨{a}, singleton_subset_iff.mpr (mem_insert_self a {b}), ?_, ?_⟩
        · intro u hu v hv huv; rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv; exact absurd rfl huv
        · intro u hu v hv huv
          have hu' := mem_sdiff.mp hu; have hv' := mem_sdiff.mp hv
          have hub : u = b := by
            rcases mem_insert.mp hu'.1 with rfl | h
            · exact absurd (mem_singleton_self u) hu'.2
            · exact mem_singleton.mp h
          have hvb : v = b := by
            rcases mem_insert.mp hv'.1 with rfl | h
            · exact absurd (mem_singleton_self v) hv'.2
            · exact mem_singleton.mp h
          exact absurd (hub.trans hvb.symm) huv
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
        have ha_m : a ∈ ({a, b, c} : Finset α) := by simp
        have hb_m : b ∈ ({a, b, c} : Finset α) := by simp
        have hc_m : c ∈ ({a, b, c} : Finset α) := by simp
        have hall_eq : miss a = miss b ∧ miss b = miss c := by
          obtain ⟨va, hva, hvaa, _, hma⟩ := hsf_nbr a ha_m
          obtain ⟨vb, hvb, hvbb, _, hmb⟩ := hsf_nbr b hb_m
          obtain ⟨vc, hvc, hvcc, _, hmc⟩ := hsf_nbr c hc_m
          simp only [mem_insert, mem_singleton] at hva hvb hvc
          rcases hva with ha' | ha' | ha'
          · exact absurd ha' hvaa
          · rw [ha'] at hma
            rcases hvc with hc' | hc' | hc'
            · rw [hc'] at hmc; exact ⟨hma, hma.symm.trans hmc.symm⟩
            · rw [hc'] at hmc; exact ⟨hma, hmc.symm⟩
            · exact absurd hc' hvcc
          · rw [ha'] at hma
            rcases hvb with hb' | hb' | hb'
            · rw [hb'] at hmb; exact ⟨hmb.symm, hmb.trans hma⟩
            · exact absurd hb' hvbb
            · rw [hb'] at hmb; exact ⟨hma.trans hmb.symm, hmb⟩
        have hnon : ¬ adj a b ∨ ¬ adj a c ∨ ¬ adj b c := by
          by_contra h; push Not at h
          exact hno3 ⟨a, ha_m, b, hb_m, c, hc_m, hab, hac, hbc, h.1, h.2.1, h.2.2, hall_eq.1, hall_eq.2⟩
        have hpick : ∀ x y z : α, ({a, b, c} : Finset α) = {x, y, z} → ¬ adj x y → M6Colorable {a, b, c} adj miss := by
          intro x y z heq hna
          rw [heq]
          refine ⟨{z}, by simp, fun u hu v hv huv => by rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv; exact absurd rfl huv, ?_⟩
          intro u hu v hv huv hadj
          obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
          simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
          rcases hu1 with rfl | rfl | rfl
          · rcases hv1 with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact absurd hadj hna
            · exact absurd rfl hv2
          · rcases hv1 with rfl | rfl | rfl
            · exact absurd (hsym _ _ hadj) hna
            · exact absurd rfl huv
            · exact absurd rfl hv2
          · exact absurd rfl hu2
        rcases hnon with h | h | h
        · exact hpick a b c rfl h
        · exact hpick a c b (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h
        · exact hpick b c a (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        obtain ⟨b, hb, hba, hab_adj, hmab⟩ := hsf_nbr a ha
        have hrem2 : ((S.erase a).erase b).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hba, hb⟩), card_erase_of_mem ha, hcard]
        obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
        have hc_er : c ∈ (S.erase a).erase b := hrem_eq ▸ mem_insert_self c {d}
        have hd_er : d ∈ (S.erase a).erase b := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self d)
        have hcb : c ≠ b := (mem_erase.mp hc_er).1
        have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc_er).2).1
        have hcS : c ∈ S := (mem_erase.mp (mem_erase.mp hc_er).2).2
        have hdb : d ≠ b := (mem_erase.mp hd_er).1
        have hda : d ≠ a := (mem_erase.mp (mem_erase.mp hd_er).2).1
        have hdS : d ∈ S := (mem_erase.mp (mem_erase.mp hd_er).2).2
        have hSeq : S = {a, b, c, d} := by
          ext x; simp only [mem_insert, mem_singleton]
          constructor
          · intro hx
            by_cases hxa : x = a; exact Or.inl hxa
            by_cases hxb : x = b; exact Or.inr (Or.inl hxb)
            have hx2 : x ∈ ({c, d} : Finset α) := hrem_eq ▸ mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
            rcases mem_insert.mp hx2 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h)))
          · rintro (rfl | rfl | rfl | rfl) <;> assumption
        have htry_pair : ∀ x y : α, x ∈ S → y ∈ S → x ≠ y → ¬ adj x y →
            (∀ u ∈ S \ {x, y}, ∀ v ∈ S \ {x, y}, u ≠ v → adj u v → miss u ≠ miss v) →
            M6Colorable S adj miss := fun x y hx hy hxy hna hrem =>
          ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy), fun u hu v hv huv => by
            rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
            · exact absurd rfl huv
            · rw [mem_singleton.mp hv']; exact hna
            · rw [mem_singleton.mp hu']; exact fun h => hna (hsym _ _ h)
            · rw [mem_singleton.mp hu', mem_singleton.mp hv'] at huv; exact absurd rfl huv, hrem⟩
        by_cases hcd_sf : adj c d ∧ miss c = miss d
        · have hcross : ¬ adj a c ∨ ¬ adj a d ∨ ¬ adj b c ∨ ¬ adj b d := by
            by_contra h; push Not at h
            exact hno4 ⟨a, ha, b, hb, c, hcS, d, hdS, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd,
              hab_adj, h.1, h.2.1, h.2.2.1, h.2.2.2, hcd_sf.1, hmab, hcd_sf.2⟩
          have hcross_ok : ∀ x y p q : α, S = {x, y, p, q} → x ≠ y →
              ¬ adj x y → miss p ≠ miss q → M6Colorable S adj miss := by
            intro x y p q hS hxy hna hmpq
            refine htry_pair x y (by rw [hS]; simp) (by rw [hS]; simp) hxy hna ?_
            intro u hu v hv huv _
            obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
            rw [hS] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
            rcases hu1 with hu1 | hu1 | hu1 | hu1 <;> rw [hu1] at hu2 huv ⊢ <;> try (exfalso; apply hu2; simp)
            · rcases hv1 with hv1 | hv1 | hv1 | hv1 <;> rw [hv1] at hv2 huv ⊢ <;> try (exfalso; apply hv2; simp)
              · exact absurd rfl huv
              · exact hmpq
            · rcases hv1 with hv1 | hv1 | hv1 | hv1 <;> rw [hv1] at hv2 huv ⊢ <;> try (exfalso; apply hv2; simp)
              · exact hmpq.symm
              · exact absurd rfl huv
          by_cases hm_eq : miss a = miss c
          · have hmc_b : miss b = miss c := hmab.symm.trans hm_eq
            have hmd_a : miss d = miss a := hcd_sf.2.symm.trans hm_eq.symm
            have hnab_c : ¬ adj a c ∨ ¬ adj b c := by
              by_contra h; push Not at h
              exact hno3 ⟨a, ha, b, hb, c, hcS, hba.symm, hca.symm, hcb.symm, hab_adj, h.1, h.2, hmab, hmc_b⟩
            have hnab_d : ¬ adj a d ∨ ¬ adj b d := by
              by_contra h; push Not at h
              exact hno3 ⟨a, ha, b, hb, d, hdS, hba.symm, hda.symm, hdb.symm, hab_adj, h.1, h.2, hmab, hmab.symm.trans hmd_a.symm⟩
            have hncd_a : ¬ adj a c ∨ ¬ adj a d := by
              by_contra h; push Not at h
              exact hno3 ⟨a, ha, c, hcS, d, hdS, hca.symm, hda.symm, hcd, h.1, h.2, hcd_sf.1, hm_eq, hcd_sf.2⟩
            have hncd_b : ¬ adj b c ∨ ¬ adj b d := by
              by_contra h; push Not at h
              exact hno3 ⟨b, hb, c, hcS, d, hdS, hcb.symm, hdb.symm, hcd, h.1, h.2, hcd_sf.1, hmc_b, hcd_sf.2⟩
            have htry2 : ∀ x y p q : α, S = {x, y, p, q} → x ≠ y →
                ¬ adj x y → ¬ adj p q → M6Colorable S adj miss := by
              intro x y p q hS hxy hna hnpq
              refine htry_pair x y (by rw [hS]; simp) (by rw [hS]; simp) hxy hna ?_
              intro u hu v hv huv hadj
              obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
              rw [hS] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
              rcases hu1 with hu1 | hu1 | hu1 | hu1 <;> rw [hu1] at hu2 huv hadj ⊢ <;> try (exfalso; apply hu2; simp)
              · rcases hv1 with hv1 | hv1 | hv1 | hv1 <;> rw [hv1] at hv2 huv hadj ⊢ <;> try (exfalso; apply hv2; simp)
                · exact absurd rfl huv
                · exact absurd hadj hnpq
              · rcases hv1 with hv1 | hv1 | hv1 | hv1 <;> rw [hv1] at hv2 huv hadj ⊢ <;> try (exfalso; apply hv2; simp)
                · exact absurd (hsym _ _ hadj) hnpq
                · exact absurd rfl huv
            rcases hnab_c with hac_n | hbc_n
            · rcases hncd_b with hbc_n' | hbd_n
              · rcases hnab_d with had_n | hbd_n'
                · exact htry2 a d b c (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hda.symm had_n hbc_n'
                · exact htry2 a c b d (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hca.symm hac_n hbd_n'
              · exact htry2 a c b d (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hca.symm hac_n hbd_n
            · rcases hncd_a with hac_n | had_n
              · rcases hnab_d with had_n' | hbd_n
                · exact htry2 a d b c (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hda.symm had_n' hbc_n
                · exact htry2 a c b d (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hca.symm hac_n hbd_n
              · exact htry2 a d b c (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hda.symm had_n hbc_n
          · have hmbd : miss b ≠ miss d := fun h => hm_eq (hmab.trans (h.trans hcd_sf.2.symm))
            have hmbc : miss b ≠ miss c := fun h => hm_eq (hmab.trans h)
            have hmad : miss a ≠ miss d := fun h => hm_eq (h.trans hcd_sf.2.symm)
            rcases hcross with h | h | h | h
            · exact hcross_ok a c b d (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hca.symm h hmbd
            · exact hcross_ok a d b c (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hda.symm h hmbc
            · exact hcross_ok b c a d (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hcb.symm h hmad
            · exact hcross_ok b d a c (by rw [hSeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hdb.symm h hm_eq
        · obtain ⟨vc, hvcS, hvcc, hvca, hmvc⟩ := hsf_nbr c hcS
          obtain ⟨vd, hvdS, hvdd, hvda, hmvd⟩ := hsf_nbr d hdS
          have hmc : miss c = miss a := by
            rw [hSeq] at hvcS; simp only [mem_insert, mem_singleton] at hvcS
            rcases hvcS with rfl | rfl | rfl | rfl
            · exact hmvc
            · exact hmvc.trans hmab.symm
            · exact absurd rfl hvcc
            · exact absurd ⟨hvca, hmvc⟩ hcd_sf
          have hmd : miss d = miss a := by
            rw [hSeq] at hvdS; simp only [mem_insert, mem_singleton] at hvdS
            rcases hvdS with rfl | rfl | rfl | rfl
            · exact hmvd
            · exact hmvd.trans hmab.symm
            · exact absurd ⟨hsym _ _ hvda, hmvd.symm⟩ hcd_sf
            · exact absurd rfl hvdd
          have hncd : ¬ adj c d := fun h => hcd_sf ⟨h, hmc.trans hmd.symm⟩
          have hnab_c : ¬ adj a c ∨ ¬ adj b c := by
            by_contra h; push Not at h
            exact hno3 ⟨a, ha, b, hb, c, hcS, hba.symm, hca.symm, hcb.symm, hab_adj, h.1, h.2, hmab, hmab.symm.trans hmc.symm⟩
          have hnab_d : ¬ adj a d ∨ ¬ adj b d := by
            by_contra h; push Not at h
            exact hno3 ⟨a, ha, b, hb, d, hdS, hba.symm, hda.symm, hdb.symm, hab_adj, h.1, h.2, hmab, hmab.symm.trans hmd.symm⟩
          have htry_sub : ∀ I : Finset α, I ⊆ S → (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) →
              (∀ u ∈ S \ I, ∀ v ∈ S \ I, u ≠ v → ¬ adj u v) → M6Colorable S adj miss :=
            fun I hI h1 h2 => ⟨I, hI, h1, fun u hu v hv huv hadj => absurd hadj (h2 u hu v hv huv)⟩
          rcases hnab_c with hac_n | hbc_n <;> rcases hnab_d with had_n | hbd_n
          · refine htry_sub {a, c, d} (by rw [hSeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl|rfl|rfl <;> simp) ?_ ?_
            · intro u hu v hv huv
              simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact absurd rfl huv
              · exact hac_n
              · exact had_n
              · exact fun h => hac_n (hsym _ _ h)
              · exact absurd rfl huv
              · exact hncd
              · exact fun h => had_n (hsym _ _ h)
              · exact fun h => hncd (hsym _ _ h)
              · exact absurd rfl huv
            · intro u hu v hv huv
              obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
              rw [hSeq] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
              have hub : u = b := by rcases hu1 with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; apply hu2; simp)
              have hvb : v = b := by rcases hv1 with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; apply hv2; simp)
              exact absurd (hub.trans hvb.symm) huv
          · refine htry_sub {a, c} (by rw [hSeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl|rfl <;> simp) ?_ ?_
            · intro u hu v hv huv; simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
              · exact absurd rfl huv
              · exact hac_n
              · exact fun h => hac_n (hsym _ _ h)
              · exact absurd rfl huv
            · intro u hu v hv huv
              obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
              rw [hSeq] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
              rcases hu1 with rfl|rfl|rfl|rfl <;> try (exfalso; apply hu2; simp)
              · rcases hv1 with rfl|rfl|rfl|rfl <;> try (exfalso; apply hv2; simp)
                · exact absurd rfl huv
                · exact hbd_n
              · rcases hv1 with rfl|rfl|rfl|rfl <;> try (exfalso; apply hv2; simp)
                · exact fun h => hbd_n (hsym _ _ h)
                · exact absurd rfl huv
          · refine htry_sub {a, d} (by rw [hSeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl|rfl <;> simp) ?_ ?_
            · intro u hu v hv huv; simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
              · exact absurd rfl huv
              · exact had_n
              · exact fun h => had_n (hsym _ _ h)
              · exact absurd rfl huv
            · intro u hu v hv huv
              obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
              rw [hSeq] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
              rcases hu1 with rfl|rfl|rfl|rfl <;> try (exfalso; apply hu2; simp)
              · rcases hv1 with rfl|rfl|rfl|rfl <;> try (exfalso; apply hv2; simp)
                · exact absurd rfl huv
                · exact hbc_n
              · rcases hv1 with rfl|rfl|rfl|rfl <;> try (exfalso; apply hv2; simp)
                · exact fun h => hbc_n (hsym _ _ h)
                · exact absurd rfl huv
          · refine htry_sub {b, c, d} (by rw [hSeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl|rfl|rfl <;> simp) ?_ ?_
            · intro u hu v hv huv; simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact absurd rfl huv
              · exact hbc_n
              · exact hbd_n
              · exact fun h => hbc_n (hsym _ _ h)
              · exact absurd rfl huv
              · exact hncd
              · exact fun h => hbd_n (hsym _ _ h)
              · exact fun h => hncd (hsym _ _ h)
              · exact absurd rfl huv
            · intro u hu v hv huv
              obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
              rw [hSeq] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
              have hua : u = a := by rcases hu1 with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; apply hu2; simp)
              have hva : v = a := by rcases hv1 with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; apply hv2; simp)
              exact absurd (hua.trans hva.symm) huv

private lemma m6_of_card_le_5 {α : Type*} [DecidableEq α]
    (S : Finset α) (adj : α → α → Prop) (hsym : ∀ u v, adj u v → adj v u)
    (miss : α → Fin 4) (hcard : S.card ≤ 5)
    (hno3 : ¬ HasSFK3 S adj miss) (hno4 : ¬ Has2FK4 S adj miss)
    (hnoC5 : ¬ HasSFC5 S adj miss) (hnoAp : ¬ Has2FApex S adj miss) :
    M6Colorable S adj miss := by
  by_cases h4 : S.card ≤ 4
  · exact m6_of_card_le_4 S.card h4 S adj hsym miss rfl hno3 hno4
  · have h5 : S.card = 5 := by omega
    by_cases hex : ∃ u ∈ S, ∀ v ∈ S, v ≠ u → adj u v → miss u ≠ miss v
    · obtain ⟨u, hu, hiso⟩ := hex
      refine m6_of_erase_sf_isolated S adj hsym miss u hu hiso
        (m6_of_card_le_4 4 le_rfl (S.erase u) adj hsym miss (by rw [card_erase_of_mem hu, h5]) ?_ ?_)
      · rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4', h5', h6', h7, h8⟩
        exact hno3 ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, c, (mem_erase.mp hc).2,
          h1, h2, h3, h4', h5', h6', h7, h8⟩
      · rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14⟩
        exact hno4 ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, c, (mem_erase.mp hc).2,
          d, (mem_erase.mp hd).2, h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14⟩
    · have hsf_nbr : ∀ u ∈ S, ∃ v ∈ S, v ≠ u ∧ adj u v ∧ miss u = miss v := fun u hu => by
        by_contra hno; apply hex; refine ⟨u, hu, fun v hv hvu hadj hm => hno ⟨v, hv, hvu, hadj, hm⟩⟩
      by_cases hall_same : ∀ u ∈ S, ∀ v ∈ S, miss u = miss v
      · have hnot_deg2 : ¬ ∀ u ∈ S, (S.filter fun v => v ≠ u ∧ adj u v).card = 2 := fun h => hnoC5 ⟨h5, hall_same, h⟩
        by_cases hdeg1 : ∃ u ∈ S, (S.filter fun v => v ≠ u ∧ adj u v).card ≤ 1
        · obtain ⟨u, hu, hdu1⟩ := hdeg1
          obtain ⟨w, hwS, hwu, huw, _⟩ := hsf_nbr u hu
          have hN_eq : S.filter (fun v => v ≠ u ∧ adj u v) = {w} := eq_of_subset_of_card_le
            (fun v hv => by
              have h1 : w ∈ S.filter (fun v => v ≠ u ∧ adj u v) := mem_filter.mpr ⟨hwS, hwu, huw⟩
              by_contra hvw
              have h2 : 2 ≤ (S.filter fun v => v ≠ u ∧ adj u v).card :=
                (card_pair (fun h => hvw (mem_singleton.mpr h))).symm.trans_le
                  (card_le_card (insert_subset hv (singleton_subset_iff.mpr h1)))
              omega)
            (by rw [card_singleton]; exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨hwS, hwu, huw⟩⟩)
          obtain ⟨I, hIsub, hIind, hrem⟩ := m6_of_card_le_4 4 le_rfl (S.erase u) adj hsym miss
            (by rw [card_erase_of_mem hu, h5])
            (by rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4', h5', h6', h7, h8⟩
                exact hno3 ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, c, (mem_erase.mp hc).2, h1, h2, h3, h4', h5', h6', h7, h8⟩)
            (by rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14⟩
                exact hno4 ⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, c, (mem_erase.mp hc).2, d, (mem_erase.mp hd).2,
                  h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14⟩)
          by_cases hwI : w ∈ I
          · refine ⟨I, hIsub.trans (erase_subset u S), hIind, ?_⟩
            intro x hx y hy hxy hadj
            obtain ⟨hxS, hxI⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyI⟩ := mem_sdiff.mp hy
            by_cases hxu : x = u
            · subst hxu
              have hyw : y = w := mem_singleton.mp (hN_eq ▸ mem_filter.mpr ⟨hyS, hxy.symm, hadj⟩)
              exact absurd (hyw ▸ hwI) hyI
            · by_cases hyu : y = u
              · subst hyu
                have hxw : x = w := mem_singleton.mp (hN_eq ▸ mem_filter.mpr ⟨hxS, hxu, hsym _ _ hadj⟩)
                exact absurd (hxw ▸ hwI) hxI
              · exact hrem x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, hxS⟩, hxI⟩)
                  y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyu, hyS⟩, hyI⟩) hxy hadj
          · refine ⟨insert u I, insert_subset hu (hIsub.trans (erase_subset u S)), ?_, ?_⟩
            · intro x hx y hy hxy hadj
              rcases mem_insert.mp hx with rfl | hxI <;> rcases mem_insert.mp hy with rfl | hyI
              · exact absurd rfl hxy
              · have hyw : y = w := mem_singleton.mp (hN_eq ▸ mem_filter.mpr ⟨(mem_erase.mp (hIsub hyI)).2, hxy.symm, hadj⟩)
                exact hwI (hyw ▸ hyI)
              · have hxw : x = w := mem_singleton.mp (hN_eq ▸ mem_filter.mpr ⟨(mem_erase.mp (hIsub hxI)).2, hxy, hsym _ _ hadj⟩)
                exact hwI (hxw ▸ hxI)
              · exact hIind x hxI y hyI hxy hadj
            · intro x hx y hy hxy hadj
              obtain ⟨hxS, hxI⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyI⟩ := mem_sdiff.mp hy
              have hxu : x ≠ u := fun h => hxI (h ▸ mem_insert_self u I)
              have hyu : y ≠ u := fun h => hyI (h ▸ mem_insert_self u I)
              exact hrem x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, hxS⟩, fun h => hxI (mem_insert_of_mem h)⟩)
                y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyu, hyS⟩, fun h => hyI (mem_insert_of_mem h)⟩) hxy hadj
        · have hex3 : ∃ v ∈ S, 3 ≤ (S.filter fun w => w ≠ v ∧ adj v w).card := by
            by_contra hno
            apply hnot_deg2; intro u hu
            have hge2 : 2 ≤ (S.filter fun w => w ≠ u ∧ adj u w).card := by
              by_contra hlt; exact hdeg1 ⟨u, hu, by omega⟩
            have hle2 : (S.filter fun w => w ≠ u ∧ adj u w).card ≤ 2 := by
              by_contra hgt; exact hno ⟨u, hu, by omega⟩
            omega
          obtain ⟨v, hvS, hdv3⟩ := hex3
          let Nv := S.filter fun w => w ≠ v ∧ adj v w
          refine ⟨Nv, filter_subset _ _, ?_, ?_⟩
          · intro x hx y hy hxy hadj
            obtain ⟨hxS, hxv, hvx⟩ := mem_filter.mp hx
            obtain ⟨hyS, hyv, hvy⟩ := mem_filter.mp hy
            exact hno3 ⟨v, hvS, x, hxS, y, hyS, hxv.symm, hyv.symm, hxy, hvx, hvy, hadj,
              hall_same v hvS x hxS, hall_same x hxS y hyS⟩
          · intro x hx y hy hxy hadj
            obtain ⟨hxS, hxN⟩ := mem_sdiff.mp hx; obtain ⟨hyS, hyN⟩ := mem_sdiff.mp hy
            have hcard_rem : (S \ Nv).card ≤ 2 := by
              have hsp := card_sdiff_add_card_inter S Nv
              rw [Finset.inter_eq_right.mpr (filter_subset _ _), h5] at hsp; omega
            have hv_rem : v ∈ S \ Nv := mem_sdiff.mpr ⟨hvS, fun h => (mem_filter.mp h).2.1 rfl⟩
            have hx_or_y : x = v ∨ y = v := by
              by_contra hno; push Not at hno
              have h3 : 3 ≤ (S \ Nv).card := by
                have hsub : ({v, x, y} : Finset α) ⊆ S \ Nv := insert_subset hv_rem (insert_subset hx (singleton_subset_iff.mpr hy))
                have h3c : ({v, x, y} : Finset α).card = 3 := by
                  rw [card_insert_of_notMem (fun h => by rcases mem_insert.mp h with h1|h2; exact hno.1 h1.symm; exact hno.2 (mem_singleton.mp h2).symm), card_pair hxy]
                exact h3c ▸ card_le_card hsub
              omega
            rcases hx_or_y with rfl | rfl
            · exact absurd (mem_filter.mpr ⟨hyS, hxy.symm, hadj⟩) hyN
            · exact absurd (mem_filter.mpr ⟨hxS, hxy, hsym _ _ hadj⟩) hxN
      · have hex_diff : ∃ x ∈ S, ∃ y ∈ S, miss x ≠ miss y := by
          by_contra hno; apply hall_same; intro u hu v hv
          by_contra hne; exact hno ⟨u, hu, v, hv, hne⟩
        obtain ⟨x0, hx0, y0, hy0, hxy_m⟩ := hex_diff
        let Fx := S.filter fun w => miss w = miss x0
        let Fy := S.filter fun w => miss w = miss y0
        have hdj_xy : Disjoint Fx Fy := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact hxy_m ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hFx_ge2 : 2 ≤ Fx.card := by
          obtain ⟨v, hvS, hvx, _, hmv⟩ := hsf_nbr x0 hx0
          exact (card_pair hvx.symm).symm.trans_le (card_le_card (insert_subset (mem_filter.mpr ⟨hx0, rfl⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvS, hmv.symm⟩))))
        have hFy_ge2 : 2 ≤ Fy.card := by
          obtain ⟨v, hvS, hvy, _, hmv⟩ := hsf_nbr y0 hy0
          exact (card_pair hvy.symm).symm.trans_le (card_le_card (insert_subset (mem_filter.mpr ⟨hy0, rfl⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvS, hmv.symm⟩))))
        have hsum_le5 : Fx.card + Fy.card ≤ 5 := by
          rw [← card_union_of_disjoint hdj_xy]; exact h5 ▸ card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        have hcover : Fx ∪ Fy = S := by
          by_contra hne
          have hlt : (Fx ∪ Fy).card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨union_subset (filter_subset _ _) (filter_subset _ _), hne⟩)
          have hex_z : (S \ (Fx ∪ Fy)).Nonempty :=
            Finset.sdiff_nonempty.mpr (fun h => hne (Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) h))
          obtain ⟨z, hz⟩ := hex_z
          obtain ⟨hzS, hzn⟩ := mem_sdiff.mp hz
          obtain ⟨w, hwS, hwz, _, hmw⟩ := hsf_nbr z hzS
          have hwn : w ∉ Fx ∪ Fy := fun hm => hzn (by
            rcases mem_union.mp hm with h1 | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨hzS, hmw.trans (mem_filter.mp h1).2⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hzS, hmw.trans (mem_filter.mp h2).2⟩))
          have h2 : 2 ≤ (S \ (Fx ∪ Fy)).card := (card_pair hwz.symm).symm.trans_le
            (card_le_card (insert_subset hz (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hwS, hwn⟩))))
          have hsp := card_sdiff_add_card_inter S (Fx ∪ Fy)
          rw [Finset.inter_eq_right.mpr (union_subset (filter_subset _ _) (filter_subset _ _)), card_union_of_disjoint hdj_xy] at hsp
          omega
        have h32 : ∃ F3 F2 : Finset α, F3.card = 3 ∧ F2.card = 2 ∧ F3 ∪ F2 = S ∧ Disjoint F3 F2 ∧
            (∃ m3 m2 : Fin 4, m3 ≠ m2 ∧ (∀ u ∈ F3, miss u = m3) ∧ (∀ u ∈ F2, miss u = m2)) := by
          have hsum5 : Fx.card + Fy.card = 5 := by rw [← card_union_of_disjoint hdj_xy, hcover, h5]
          by_cases hFx3 : Fx.card = 3
          · exact ⟨Fx, Fy, hFx3, by omega, hcover, hdj_xy,
              miss x0, miss y0, hxy_m, fun u hu => (mem_filter.mp hu).2, fun u hu => (mem_filter.mp hu).2⟩
          · have hFy3 : Fy.card = 3 := by omega
            exact ⟨Fy, Fx, hFy3, by omega,
              by rw [union_comm]; exact hcover, hdj_xy.symm,
              miss y0, miss x0, hxy_m.symm, fun u hu => (mem_filter.mp hu).2, fun u hu => (mem_filter.mp hu).2⟩
        obtain ⟨F3, F2, hF3c, hF2c, hUn, hdj32, m3, m2, hm32, hF3m, hF2m⟩ := h32
        obtain ⟨d, e, hde, hF2_eq⟩ := Finset.card_eq_two.mp hF2c
        have hdF2 : d ∈ F2 := hF2_eq ▸ mem_insert_self d {e}
        have heF2 : e ∈ F2 := hF2_eq ▸ mem_insert_of_mem (mem_singleton_self e)
        have hdS : d ∈ S := hUn ▸ mem_union_right _ hdF2
        have heS : e ∈ S := hUn ▸ mem_union_right _ heF2
        have hde_adj : adj d e := by
          obtain ⟨v, hvS, hvd, hdv, hmv⟩ := hsf_nbr d hdS
          have hvF2 : v ∈ F2 := by
            rcases mem_union.mp (hUn.symm ▸ hvS) with h3 | h2
            · exact absurd ((hF2m d hdF2).symm.trans (hmv.trans (hF3m v h3))) hm32.symm
            · exact h2
          rcases mem_insert.mp (hF2_eq ▸ hvF2) with rfl | hv'
          · exact absurd rfl hvd
          · rw [mem_singleton.mp hv'] at hdv; exact hdv
        obtain ⟨u1, u2, u3, h12, h13, h23, hF3_eq⟩ := Finset.card_eq_three.mp hF3c
        have hF3_nbr : ∀ u ∈ F3, ∃ v ∈ F3, v ≠ u ∧ adj u v := fun u hu => by
          obtain ⟨v, hvS, hvu, huv, hmv⟩ := hsf_nbr u (hUn ▸ mem_union_left _ hu)
          refine ⟨v, ?_, hvu, huv⟩
          rcases mem_union.mp (hUn.symm ▸ hvS) with h3 | h2
          · exact h3
          · exact absurd ((hF3m u hu).symm.trans (hmv.trans (hF2m v h2))) hm32
        have hP3 : ∃ a b c : α, F3 = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj a b ∧ adj c b ∧ ¬ adj a c := by
          have hu1 : u1 ∈ F3 := hF3_eq ▸ by simp
          have hu2 : u2 ∈ F3 := hF3_eq ▸ by simp
          have hu3 : u3 ∈ F3 := hF3_eq ▸ by simp
          have hno_tri : ¬ (adj u1 u2 ∧ adj u1 u3 ∧ adj u2 u3) := fun ⟨h1, h2, h3⟩ =>
            hno3 ⟨u1, hUn ▸ mem_union_left _ hu1, u2, hUn ▸ mem_union_left _ hu2, u3, hUn ▸ mem_union_left _ hu3,
              h12, h13, h23, h1, h2, h3, (hF3m u1 hu1).trans (hF3m u2 hu2).symm, (hF3m u2 hu2).trans (hF3m u3 hu3).symm⟩
          by_cases h12a : adj u1 u2
          · by_cases h13a : adj u1 u3
            · have h23n : ¬ adj u2 u3 := fun h => hno_tri ⟨h12a, h13a, h⟩
              exact ⟨u2, u1, u3, by rw [hF3_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩,
                h12.symm, h23, h13, hsym _ _ h12a, hsym _ _ h13a, h23n⟩
            · obtain ⟨v, hv, hv3_ne, h3v⟩ := hF3_nbr u3 hu3
              rw [hF3_eq] at hv; simp only [mem_insert, mem_singleton] at hv
              rcases hv with hv1 | hv2 | hv3
              · rw [hv1] at h3v; exact absurd (hsym _ _ h3v) h13a
              · rw [hv2] at h3v; exact ⟨u1, u2, u3, hF3_eq, h12, h13, h23, h12a, h3v, h13a⟩
              · exact absurd hv3 hv3_ne
          · obtain ⟨v1, hv1, hv1n, h1v⟩ := hF3_nbr u1 hu1
            obtain ⟨v2, hv2, hv2n, h2v⟩ := hF3_nbr u2 hu2
            rw [hF3_eq] at hv1 hv2; simp only [mem_insert, mem_singleton] at hv1 hv2
            have h13a : adj u1 u3 := by
              rcases hv1 with rfl|rfl|rfl; exact absurd rfl hv1n; exact absurd h1v h12a; exact h1v
            have h23a : adj u2 u3 := by
              rcases hv2 with rfl|rfl|rfl; exact absurd (hsym _ _ h2v) h12a; exact absurd rfl hv2n; exact h2v
            exact ⟨u1, u3, u2, by rw [hF3_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩,
              h13, h12, h23.symm, h13a, h23a, h12a⟩
        obtain ⟨a, b, c, hF3_abc, hab, hac, hbc, hab_a, hcb_a, hnac⟩ := hP3
        have haF3 : a ∈ F3 := hF3_abc ▸ by simp
        have hbF3 : b ∈ F3 := hF3_abc ▸ by simp
        have hcF3 : c ∈ F3 := hF3_abc ▸ by simp
        have haS : a ∈ S := hUn ▸ mem_union_left _ haF3
        have hbS : b ∈ S := hUn ▸ mem_union_left _ hbF3
        have hcS : c ∈ S := hUn ▸ mem_union_left _ hcF3
        have had : a ≠ d := fun h => Finset.disjoint_left.mp hdj32 haF3 (h ▸ hdF2)
        have hae : a ≠ e := fun h => Finset.disjoint_left.mp hdj32 haF3 (h ▸ heF2)
        have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hdj32 hbF3 (h ▸ hdF2)
        have hbe : b ≠ e := fun h => Finset.disjoint_left.mp hdj32 hbF3 (h ▸ heF2)
        have hcd' : c ≠ d := fun h => Finset.disjoint_left.mp hdj32 hcF3 (h ▸ hdF2)
        have hce : c ≠ e := fun h => Finset.disjoint_left.mp hdj32 hcF3 (h ▸ heF2)
        have htry_bx : ∀ x y : α, ({d, e} : Finset α) = {x, y} → x ≠ y → b ≠ x → ¬ adj b x →
            M6Colorable S adj miss := fun x y hxy_eq _ _ hnbx => by
          have hxF2 : x ∈ F2 := hF2_eq.symm ▸ (hxy_eq.symm ▸ mem_insert_self x {y})
          have hyF2 : y ∈ F2 := hF2_eq.symm ▸ (hxy_eq.symm ▸ mem_insert_of_mem (mem_singleton_self y))
          refine ⟨{b, x}, insert_subset hbS (singleton_subset_iff.mpr (hUn ▸ mem_union_right _ hxF2)), ?_, ?_⟩
          · intro u hu v hv huv; simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
            · exact absurd rfl huv
            · exact hnbx
            · exact fun h => hnbx (hsym _ _ h)
            · exact absurd rfl huv
          · intro u hu v hv huv hadj
            obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
            have hS' : S = {a, b, c, x, y} := by
              rw [← hUn, hF3_abc, hF2_eq, hxy_eq]; ext w; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
            rw [hS'] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
            rcases hu1 with hu1|hu1|hu1|hu1|hu1 <;> rw [hu1] at hu2 huv hadj ⊢ <;> try (exfalso; apply hu2; simp)
            · rcases hv1 with hv1|hv1|hv1|hv1|hv1 <;> rw [hv1] at hv2 huv hadj ⊢ <;> try (exfalso; apply hv2; simp)
              · exact absurd rfl huv
              · exact absurd hadj hnac
              · rw [hF3m a haF3, hF2m y hyF2]; exact hm32
            · rcases hv1 with hv1|hv1|hv1|hv1|hv1 <;> rw [hv1] at hv2 huv hadj ⊢ <;> try (exfalso; apply hv2; simp)
              · exact absurd (hsym _ _ hadj) hnac
              · exact absurd rfl huv
              · rw [hF3m c hcF3, hF2m y hyF2]; exact hm32
            · rcases hv1 with hv1|hv1|hv1|hv1|hv1 <;> rw [hv1] at hv2 huv hadj ⊢ <;> try (exfalso; apply hv2; simp)
              · rw [hF2m y hyF2, hF3m a haF3]; exact hm32.symm
              · rw [hF2m y hyF2, hF3m c hcF3]; exact hm32.symm
              · exact absurd rfl huv
        by_cases hbd_a : adj b d
        · by_cases hbe_a : adj b e
          · have htry_acx : ∀ x y : α, ({d, e} : Finset α) = {x, y} → ¬ adj a x → ¬ adj c x →
                M6Colorable S adj miss := fun x y hxy_eq hnax hncx => by
              have hxF2 : x ∈ F2 := hF2_eq.symm ▸ (hxy_eq.symm ▸ mem_insert_self x {y})
              have hyF2 : y ∈ F2 := hF2_eq.symm ▸ (hxy_eq.symm ▸ mem_insert_of_mem (mem_singleton_self y))
              refine ⟨{a, c, x}, insert_subset haS (insert_subset hcS (singleton_subset_iff.mpr (hUn ▸ mem_union_right _ hxF2))), ?_, ?_⟩
              · intro u hu v hv huv; simp only [mem_insert, mem_singleton] at hu hv
                rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
                · exact absurd rfl huv
                · exact hnac
                · exact hnax
                · exact fun h => hnac (hsym _ _ h)
                · exact absurd rfl huv
                · exact hncx
                · exact fun h => hnax (hsym _ _ h)
                · exact fun h => hncx (hsym _ _ h)
                · exact absurd rfl huv
              · intro u hu v hv huv _
                obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu; obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
                have hS' : S = {a, b, c, x, y} := by
                  rw [← hUn, hF3_abc, hF2_eq, hxy_eq]; ext w; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                rw [hS'] at hu1 hv1; simp only [mem_insert, mem_singleton] at hu1 hv1 hu2 hv2
                rcases hu1 with hu1|hu1|hu1|hu1|hu1 <;> rw [hu1] at hu2 huv ⊢ <;> try (exfalso; apply hu2; simp)
                · rcases hv1 with hv1|hv1|hv1|hv1|hv1 <;> rw [hv1] at hv2 huv ⊢ <;> try (exfalso; apply hv2; simp)
                  · exact absurd rfl huv
                  · rw [hF3m b hbF3, hF2m y hyF2]; exact hm32
                · rcases hv1 with hv1|hv1|hv1|hv1|hv1 <;> rw [hv1] at hv2 huv ⊢ <;> try (exfalso; apply hv2; simp)
                  · rw [hF2m y hyF2, hF3m b hbF3]; exact hm32.symm
                  · exact absurd rfl huv
            by_cases had_a : adj a d
            · by_cases hce_a : adj c e
              · exfalso
                exact hnoAp ⟨b, hbS, a, haS, c, hcS, d, hdS, e, heS,
                  hab, hac, had, hae, hbc, hbd, hbe, hcd', hce, hde,
                  (hF3m a haF3).trans (hF3m b hbF3).symm, (hF3m c hcF3).trans (hF3m b hbF3).symm,
                  (hF2m d hdF2).trans (hF2m e heF2).symm, by rw [hF2m d hdF2, hF3m b hbF3]; exact hm32.symm,
                  hab_a, hcb_a, hnac, hsym _ _ hbd_a, hsym _ _ hbe_a, hde_adj, had_a, hce_a⟩
              · by_cases hae_a : adj a e
                · exfalso
                  exact hno4 ⟨a, haS, b, hbS, d, hdS, e, heS, hab, had, hae, hbd, hbe, hde,
                    hab_a, had_a, hae_a, hbd_a, hbe_a, hde_adj,
                    (hF3m a haF3).trans (hF3m b hbF3).symm, (hF2m d hdF2).trans (hF2m e heF2).symm⟩
                · exact htry_acx e d (Finset.pair_comm d e) hae_a hce_a
            · by_cases hcd_a : adj c d
              · by_cases hae_a : adj a e
                · exfalso
                  exact hnoAp ⟨b, hbS, c, hcS, a, haS, d, hdS, e, heS,
                    hbc.symm, hac.symm, hcd', hce, hab.symm, hbd, hbe, had, hae, hde,
                    (hF3m c hcF3).trans (hF3m b hbF3).symm, (hF3m a haF3).trans (hF3m b hbF3).symm,
                    (hF2m d hdF2).trans (hF2m e heF2).symm, by rw [hF2m d hdF2, hF3m b hbF3]; exact hm32.symm,
                    hcb_a, hab_a, fun h => hnac (hsym _ _ h), hsym _ _ hbd_a, hsym _ _ hbe_a, hde_adj, hcd_a, hae_a⟩
                · by_cases hce_a : adj c e
                  · exfalso
                    exact hno4 ⟨c, hcS, b, hbS, d, hdS, e, heS, hbc.symm, hcd', hce, hbd, hbe, hde,
                      hcb_a, hcd_a, hce_a, hbd_a, hbe_a, hde_adj,
                      (hF3m c hcF3).trans (hF3m b hbF3).symm, (hF2m d hdF2).trans (hF2m e heF2).symm⟩
                  · exact htry_acx e d (Finset.pair_comm d e) hae_a hce_a
              · exact htry_acx d e rfl had_a hcd_a
          · exact htry_bx e d (Finset.pair_comm d e) hde.symm hbe hbe_a
        · exact htry_bx d e rfl hde hbd hbd_a

/- Part 2: Canonical `cls2` / `cls3` bitmask tables and instant `decide` verification. -/

private def pop13 (m : Nat) : Nat :=
  (List.range 13).foldl (fun acc i => acc + ((m >>> i) &&& 1)) 0

private def maskA1 : Nat := 1170
private def maskA2 : Nat := 2340
private def maskA3 (isCls2 : Bool) : Nat := if isCls2 then 4642 else 4674
private def maskB (r : Fin 4) : Nat :=
  match r.1 with | 0 => 15 | 1 => 113 | 2 => 897 | _ => 7169

private def bL4 (isCls2 : Bool) : List Nat :=
  [15, 113, 897, 7169, 1170, 2340, maskA3 isCls2]

private def isValidNoS4 (isCls2 : Bool) (m : Nat) : Bool :=
  pop13 m == 3 &&
  (bL4 isCls2).all (fun b => pop13 (m &&& b) ≤ 1) &&
  ((m &&& (maskA1 ||| maskA2)) != 0)

private def fibTable (isCls2 : Bool) (r : Fin 4) : List Nat :=
  match isCls2, r.1 with
  | true, 0 => [4368, 2576, 2240, 4288, 1344, 4416, 1600, 2624]
  | true, 1 => [4228, 1540, 2184, 4232, 1288, 4360, 1544, 2568]
  | true, 2 => [2114, 4116, 1092, 4164, 2072, 4120, 1064, 1096, 2120]
  | true, _ => [322, 532, 196, 580, 280, 536, 168, 200, 328]
  | false, 0 => [4368, 2576, 4256, 1568, 2240, 1344]
  | false, 1 => [4228, 1540, 2184, 4232, 1288, 4360, 1544, 2568]
  | false, 2 => [4116, 1092, 2072, 4120, 1064, 4136, 1096, 2120]
  | false, _ => [532, 196, 280, 536, 168, 552, 200, 328]

private def checkTableComplete (isCls2 : Bool) : Bool :=
  (List.range 13).all fun i =>
    (List.range 13).all fun j =>
      if j ≤ i then true else
      (List.range 13).all fun k =>
        if k ≤ j then true else
        let m := (1 <<< i) ||| (1 <<< j) ||| (1 <<< k)
        if !isValidNoS4 isCls2 m then true else
        (List.finRange 4).any fun r => (m &&& maskB r == 0) && (fibTable isCls2 r).contains m

private lemma table_complete_bool : checkTableComplete true = true ∧ checkTableComplete false = true := by
  decide

private def adjM (a b : Nat) : Bool := (a &&& b) != 0
private def compatM (a b : Nat) : Bool := pop13 (a &&& b) ≤ 1
private def can5M (isCls2 : Bool) (a : Nat) : Bool := (a &&& maskA3 isCls2) == 0

private def checkNo2FK4 (isCls2 : Bool) : Bool :=
  (List.finRange 4).all fun r1 =>
    let F1 := fibTable isCls2 r1
    F1.all fun a => F1.all fun b =>
      if a ≥ b || !(compatM a b && adjM a b) then true else
      (List.finRange 4).all fun r2 =>
        if r2.1 < r1.1 then true else
        let F2 := fibTable isCls2 r2
        F2.all fun c => F2.all fun d =>
          if c ≥ d || !(compatM c d && adjM c d) then true else
          if c == a || c == b || d == a || d == b then true else
          !(compatM a c && adjM a c && compatM a d && adjM a d &&
            compatM b c && adjM b c && compatM b d && adjM b d)

private lemma no2FK4_bool : checkNo2FK4 true = true ∧ checkNo2FK4 false = true := by
  decide

private def hubTable (isCls2 : Bool) (r : Fin 4) : List Nat :=
  match isCls2, r.1 with
  | true, 0 => [1344, 2240]
  | true, 1 => [1288, 2184]
  | true, 2 => [1096, 2120]
  | true, _ => [200, 328]
  | false, 0 => []
  | false, 1 => [1288, 2184]
  | false, 2 => [1064, 2072]
  | false, _ => [168, 280]

private def checkHubs (isCls2 : Bool) : Bool :=
  (List.finRange 4).all fun r =>
    let F := fibTable isCls2 r
    let H := hubTable isCls2 r
    H.all (can5M isCls2) &&
    F.all fun a => F.all fun b =>
      if a ≥ b || !(compatM a b && adjM a b) then true else
      F.all fun c =>
        if b ≥ c || !(compatM a c && adjM a c && compatM b c && adjM b c) then true else
        H.contains a || H.contains b || H.contains c

private def checkCompatK3SameHub (isCls2 : Bool) : Bool :=
  (List.finRange 4).all fun r =>
    let F := fibTable isCls2 r
    let H := hubTable isCls2 r
    H.all fun h1 =>
      let N1 := F.filter fun x => x != h1 && compatM h1 x && adjM h1 x
      N1.all fun b1 => N1.all fun c1 =>
        if b1 ≥ c1 || !(compatM b1 c1 && adjM b1 c1) then true else
        H.all fun h2 =>
          if h2 == h1 || !((h1 == h2 || compatM h1 h2) && (b1 == h2 || compatM b1 h2) && (c1 == h2 || compatM c1 h2)) then true else
          let N2 := F.filter fun x => x != h2 && compatM h2 x && adjM h2 x &&
            (h1 == x || compatM h1 x) && (b1 == x || compatM b1 x) && (c1 == x || compatM c1 x)
          N2.all fun b2 => N2.all fun c2 =>
            if b2 ≥ c2 then true else !(compatM b2 c2 && adjM b2 c2)

private lemma hubs_bool : checkHubs true = true ∧ checkHubs false = true ∧
    checkCompatK3SameHub true = true ∧ checkCompatK3SameHub false = true := by
  decide

private def s0Table (isCls2 : Bool) (r : Fin 4) : List Nat :=
  (fibTable isCls2 r).filter fun m => !can5M isCls2 m

private def checkS0NoC5 (isCls2 : Bool) : Bool :=
  (List.finRange 4).all fun r =>
    let F := s0Table isCls2 r
    F.all fun a =>
      (F.filter fun b => b != a && compatM a b && adjM a b).all fun b =>
        (F.filter fun c => c != a && c != b && compatM a c && compatM b c && adjM b c).all fun c =>
          (F.filter fun d => d != a && d != b && d != c && compatM a d && compatM b d && compatM c d && adjM c d).all fun d =>
            (F.filter fun e => e != a && e != b && e != c && e != d && compatM a e && compatM b e && compatM c e && compatM d e && adjM d e).all fun e =>
              !adjM e a

private lemma s0NoC5_bool : checkS0NoC5 true = true ∧ checkS0NoC5 false = true := by
  decide

private def checkS0NoApex (isCls2 : Bool) : Bool :=
  (List.finRange 4).all fun r1 =>
    let F1 := s0Table isCls2 r1
    F1.all fun b =>
      let N1 := F1.filter fun x => x != b && compatM x b && adjM x b
      N1.all fun a => N1.all fun c =>
        if a ≥ c || adjM a c || !compatM a c then true else
        (List.finRange 4).all fun r2 =>
          if r2 == r1 then true else
          let F2 := (s0Table isCls2 r2).filter fun x => compatM x b && adjM x b
          F2.all fun d => F2.all fun e =>
            if d == e || !(compatM d e && adjM d e) then true else
            !(compatM a d && adjM a d && compatM a e && compatM c d && compatM c e && adjM c e)

private lemma s0NoApex_bool : checkS0NoApex true = true ∧ checkS0NoApex false = true := by
  decide

/- Part 3: Clean `Finset (Fin 13)` ↔ `Nat` bitmask bridge. -/

private def toMask (s : Block13) : Nat :=
  (List.finRange 13).foldl (fun acc v => if decide (v ∈ s) then acc ||| (1 <<< v.1) else acc) 0

private lemma testBit_one_eq (n : Nat) : Nat.testBit 1 n = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; decide
  · simp only [decide_eq_false h]
    cases hb : Nat.testBit 1 n
    · rfl
    · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb) h

private lemma testBit_foldl_or (l : List (Fin 13)) (p : Fin 13 → Bool) (init : Nat) (k : Nat) :
    (l.foldl (fun acc v => if p v then acc ||| (1 <<< v.1) else acc) init).testBit k =
    (init.testBit k || l.any fun v => p v && (v.1 == k)) := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    cases hp : p a
    · simp
    · simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq]
      by_cases hka : a.1 = k
      · subst hka; simp
      · have hne : (a.1 == k) = false := beq_false_of_ne hka
        have hfalse : (decide (a.1 ≤ k) && decide (k - a.1 = 0)) = false := by
          cases h1 : decide (a.1 ≤ k) <;> cases h2 : decide (k - a.1 = 0) <;> (simp_all; try omega)
        simp [hne, hfalse]

private lemma testBit_toMask (s : Block13) (k : Nat) :
    (toMask s).testBit k = if h : k < 13 then decide (⟨k, h⟩ ∈ s) else false := by
  unfold toMask
  rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or]
  split_ifs with hk
  · cases h : decide (⟨k, hk⟩ ∈ s)
    · rw [List.any_eq_false]; intro v _; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rintro ⟨hvs, rfl⟩
      have : (⟨v.1, hk⟩ : Fin 13) = v := Fin.ext rfl
      rw [this] at h; exact absurd hvs (of_decide_eq_false h)
    · rw [List.any_eq_true]; exact ⟨⟨k, hk⟩, List.mem_finRange _, by simp [h]⟩
  · rw [List.any_eq_false]; intro v _; simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨_, rfl⟩; exact hk v.2

private lemma toMask_inter (a b : Block13) : toMask (a ∩ b) = toMask a &&& toMask b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_toMask, testBit_toMask, testBit_toMask]
  split_ifs with hk
  · simp [mem_inter]
  · simp

private lemma toMask_union (a b : Block13) : toMask (a ∪ b) = toMask a ||| toMask b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, testBit_toMask, testBit_toMask, testBit_toMask]
  split_ifs with hk
  · simp [mem_union]
  · simp

private lemma toMask_inj : Function.Injective toMask := by
  intro a b h
  ext v
  have hv := congrArg (fun n => n.testBit v.1) h
  rw [testBit_toMask, testBit_toMask, dif_pos v.2, dif_pos v.2] at hv
  simpa using hv

private lemma foldl_add_shift (l : List Nat) (f : Nat → Nat) (init : Nat) :
    l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; omega

private lemma pop13_toMask (s : Block13) : pop13 (toMask s) = s.card := by
  unfold pop13
  rw [foldl_add_shift, Nat.zero_add]
  have h1 : ∀ i ∈ List.range 13, ((toMask s >>> i) &&& 1) = if h : i < 13 then (if ⟨i, h⟩ ∈ s then 1 else 0) else 0 := by
    intro i hi
    have hi13 : i < 13 := List.mem_range.mp hi
    have hbit : ((toMask s >>> i) &&& 1) = if (toMask s).testBit i then 1 else 0 := by
      rw [Nat.testBit, Nat.and_one_is_mod]
      have hlt : (toMask s >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases h : (toMask s >>> i) % 2 with
      | zero => simp [h]
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0; simp [h]
    rw [hbit, testBit_toMask, dif_pos hi13, dif_pos hi13]
    by_cases hm : (⟨i, hi13⟩ : Fin 13) ∈ s <;> simp [hm]
  have hmap : (List.range 13).map (fun i => ((toMask s >>> i) &&& 1)) =
      (List.finRange 13).map (fun v : Fin 13 => if v ∈ s then 1 else 0) := by
    refine List.ext_getElem (by simp) fun idx h1' h2' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    have hidx : idx < 13 := by simpa using h1'
    rw [h1 idx (List.mem_range.mpr hidx), dif_pos hidx]
    rfl
  rw [hmap]
  have hsum : ((List.finRange 13).map (fun v : Fin 13 => if v ∈ s then 1 else 0)).sum =
      ∑ v : Fin 13, if v ∈ s then 1 else 0 := by
    have h1 := List.sum_toFinset (fun v : Fin 13 => if v ∈ s then 1 else 0) (List.nodup_finRange 13)
    have h2 : (List.finRange 13).toFinset = Finset.univ := by ext v; simp
    rw [h2] at h1; exact h1.symm
  rw [hsum, sum_boole, Nat.cast_id]
  congr 1; ext v; simp

private lemma toMask_disj_iff (a b : Block13) : (toMask a &&& toMask b == 0) = true ↔ Disjoint a b := by
  rw [beq_iff_eq, ← toMask_inter, Finset.disjoint_iff_inter_eq_empty]
  constructor
  · intro h; apply toMask_inj; rw [h]; decide
  · intro h; rw [h]; decide

private lemma adjM_toMask_iff (a b : Block13) : adjM (toMask a) (toMask b) = true ↔ (a ∩ b).Nonempty := by
  unfold adjM
  rw [bne_iff_ne, ← toMask_inter, Finset.nonempty_iff_ne_empty]
  constructor
  · intro h he; apply h; rw [he]; decide
  · intro h he; apply h; apply toMask_inj; rw [he]; decide

private lemma compatM_toMask_iff (a b : Block13) : compatM (toMask a) (toMask b) = true ↔ (a ∩ b).card ≤ 1 := by
  unfold compatM; rw [← toMask_inter, pop13_toMask, decide_eq_true_eq]

private lemma toMask_triple (a b c : Fin 13) (_hab : a.1 < b.1) (_hbc : b.1 < c.1) :
    toMask ({a, b, c} : Block13) = (1 <<< a.1) ||| (1 <<< b.1) ||| (1 <<< c.1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_toMask, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft, testBit_one_eq, testBit_one_eq, testBit_one_eq]
  have hbit : ∀ x : Fin 13, (decide (x.1 ≤ k) && decide (k - x.1 = 0)) = decide (k = x.1) := fun x => by
    by_cases h : k = x.1
    · subst h; simp
    · simp only [decide_eq_false h, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hbit a, hbit b, hbit c]
  split_ifs with hk
  · simp only [mem_insert, mem_singleton]
    by_cases h1 : k = a.1
    · simp [h1]
    · by_cases h2 : k = b.1
      · simp [h2]
      · by_cases h3 : k = c.1
        · simp [h3]
        · have hn1 : (⟨k, hk⟩ : Fin 13) ≠ a := fun h => h1 (congrArg Fin.val h)
          have hn2 : (⟨k, hk⟩ : Fin 13) ≠ b := fun h => h2 (congrArg Fin.val h)
          have hn3 : (⟨k, hk⟩ : Fin 13) ≠ c := fun h => h3 (congrArg Fin.val h)
          simp [h1, h2, h3, hn1, hn2, hn3]
  · have hn1 : k ≠ a.1 := fun h => hk (h ▸ a.2)
    have hn2 : k ≠ b.1 := fun h => hk (h ▸ b.2)
    have hn3 : k ≠ c.1 := fun h => hk (h ▸ c.2)
    simp [hn1, hn2, hn3]

/- Part 4: Canonical `L_4` (`cls2` and `cls3`) coloring proof. -/

private def cB (r : Fin 4) : Block13 :=
  match r.1 with
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 4, 5, 6}
  | 2 => {0, 7, 8, 9}
  | _ => {0, 10, 11, 12}

private def cA1 : Block13 := {1, 4, 7, 10}
private def cA2 : Block13 := {2, 5, 8, 11}
private def cA3 (isCls2 : Bool) : Block13 := if isCls2 then {1, 5, 9, 12} else {1, 6, 9, 12}

private lemma toMask_canon :
    (∀ r : Fin 4, toMask (cB r) = maskB r) ∧
    toMask cA1 = maskA1 ∧ toMask cA2 = maskA2 ∧
    toMask (cA3 true) = maskA3 true ∧ toMask (cA3 false) = maskA3 false := by
  refine ⟨fun r => ?_, by decide, by decide, by decide, by decide⟩
  fin_cases r <;> decide

private lemma color7_of_canon_L4 (isCls2 : Bool) (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12)
    (hL4_eq : mkL4 L = {cB 0, cB 1, cB 2, cB 3, cA1, cA2, cA3 isCls2}) :
    ∃ c3 : ↑(mkL3 L) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  have hL4_card : (mkL4 L).card = 7 := by
    rw [hL4_eq]; cases isCls2 <;> decide
  have hB_mem : ∀ r : Fin 4, cB r ∈ mkL4 L := fun r => by
    rw [hL4_eq]; fin_cases r <;> simp
  have hA1_mem : cA1 ∈ mkL4 L := by rw [hL4_eq]; simp
  have hA2_mem : cA2 ∈ mkL4 L := by rw [hL4_eq]; simp
  have hA3_mem : cA3 isCls2 ∈ mkL4 L := by rw [hL4_eq]; simp
  let T := L.filter fun b => b.card = 3
  have hT_le5 : T.card ≤ 5 := by
    have hsp : mkL3 L = mkL4 L ∪ T := by
      ext b; simp only [mkL3, mkL4, T, mem_filter, mem_union]
      constructor
      · intro ⟨hL, h3⟩; have := hb4 b hL; by_cases h4 : b.card = 4; exact Or.inl ⟨hL, h4⟩; exact Or.inr ⟨hL, by omega⟩
      · rintro (⟨hL, h4⟩ | ⟨hL, h3⟩) <;> exact ⟨hL, by omega⟩
    have hdj : Disjoint (mkL4 L) T := by
      rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    rw [hsp, card_union_of_disjoint hdj, hL4_card] at hL3_12; omega
  have h0_d4 : mkD4 L 0 = 4 := by
    have hsub : ({cB 0, cB 1, cB 2, cB 3} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ (0 : Fin 13) ∈ b := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp (hB_mem 0)).1, (mem_filter.mp (hB_mem 0)).2, by decide⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (hB_mem 1)).1, (mem_filter.mp (hB_mem 1)).2, by decide⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (hB_mem 2)).1, (mem_filter.mp (hB_mem 2)).2, by decide⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (hB_mem 3)).1, (mem_filter.mp (hB_mem 3)).2, by decide⟩
    have hge4 : 4 ≤ mkD4 L 0 := (show ({cB 0, cB 1, cB 2, cB 3} : Finset Block13).card = 4 by decide) ▸ card_le_card hsub
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 0
    change (L.filter fun e => e.card = 2 ∧ (0 : Fin 13) ∈ e).card + 3 * mkD4 L 0 +
      2 * (L.filter fun b => b.card = 3 ∧ (0 : Fin 13) ∈ b).card = 12 at h12
    omega
  have ht_no0 : ∀ t ∈ T, (0 : Fin 13) ∉ t := fun t ht h0t => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 0
    change (L.filter fun e => e.card = 2 ∧ (0 : Fin 13) ∈ e).card + 3 * mkD4 L 0 +
      2 * (L.filter fun b => b.card = 3 ∧ (0 : Fin 13) ∈ b).card = 12 at h12
    have hpos : 1 ≤ (L.filter fun b => b.card = 3 ∧ (0 : Fin 13) ∈ b).card :=
      Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, h0t⟩⟩
    omega
  -- Every t ∈ T misses a unique cB r!
  have ht_miss : ∀ t ∈ T, ∃ r : Fin 4, Disjoint t (cB r) := fun t ht => by
    by_contra hno; push Not at hno
    have hge1 : ∀ r : Fin 4, 1 ≤ (t ∩ cB r).card := fun r =>
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hno r))
    have h0_cB : ∀ r1 r2 : Fin 4, r1 ≠ r2 → ∀ v : Fin 13, v ∈ cB r1 → v ∈ cB r2 → v = 0 := by decide
    have hdj_B : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun r => t ∩ cB r) := by
      intro r1 _ r2 _ hr
      rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
      have h0v : v = 0 := h0_cB r1 r2 hr v (mem_inter.mp hv1).2 (mem_inter.mp hv2).2
      exact ht_no0 t ht (h0v ▸ (mem_inter.mp hv1).1)
    have h4le : 4 ≤ (Finset.univ.biUnion fun r : Fin 4 => t ∩ cB r).card := by
      rw [card_biUnion hdj_B]
      have := sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun r _ => hge1 r
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this; exact this
    have hle3 : (Finset.univ.biUnion fun r : Fin 4 => t ∩ cB r).card ≤ 3 :=
      (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)).trans (le_of_eq (mem_filter.mp ht).2)
    omega
  choose miss hmiss_disj using ht_miss
  let missF : Block13 → Fin 4 := fun t => if h : t ∈ T then miss t h else 0
  have hmiss_disj' : ∀ t ∈ T, Disjoint t (cB (missF t)) := fun t ht => by
    dsimp only [missF]; rw [dif_pos ht]; exact hmiss_disj t ht
  have hmiss_uniq : ∀ t ∈ T, ∀ r : Fin 4, Disjoint t (cB r) → r = missF t := by
    intro t ht r hdj
    by_contra hne
    have hsub : t ⊆ Finset.univ \ (cB r ∪ cB (missF t)) := fun v hv =>
      mem_sdiff.mpr ⟨mem_univ v, fun hu => by
        rcases mem_union.mp hu with h1 | h2
        · exact Finset.disjoint_left.mp hdj hv h1
        · exact Finset.disjoint_left.mp (hmiss_disj' t ht) hv h2⟩
    -- Actually even simpler: t has 3 elements outside cB r ∪ cB (missF t), which is contained in the other 2 cB's,
    -- each of which hits t in ≤ 1 element ⇒ t.card ≤ 2!
    have hne4 : ∀ s : Fin 4, t ≠ cB s := fun s h => by
      have := (mem_filter.mp ht).2; rw [h] at this
      have hc4 : (cB s).card = 4 := by fin_cases s <;> decide
      omega
    have hle1 : ∀ s : Fin 4, (t ∩ cB s).card ≤ 1 := fun s =>
      hlin t (mem_filter.mp ht).1 (cB s) (mem_filter.mp (hB_mem s)).1 (hne4 s)
    have hcov13 : ∀ v : Fin 13, ∃ s : Fin 4, v ∈ cB s := by decide
    have hsub2 : t ⊆ ((Finset.univ.erase r).erase (missF t)).biUnion fun s => t ∩ cB s := fun v hv => by
      obtain ⟨s, hvs⟩ := hcov13 v
      refine mem_biUnion.mpr ⟨s, mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp (hmiss_disj' t ht) hv (h ▸ hvs),
        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdj hv (h ▸ hvs), mem_univ s⟩⟩, mem_inter.mpr ⟨hv, hvs⟩⟩
    have hcard_le : t.card ≤ 2 := by
      calc t.card ≤ (((Finset.univ.erase r).erase (missF t)).biUnion fun s => t ∩ cB s).card := card_le_card hsub2
        _ ≤ ∑ s ∈ (Finset.univ.erase r).erase (missF t), (t ∩ cB s).card := card_biUnion_le
        _ ≤ ∑ _s ∈ (Finset.univ.erase r).erase (missF t), 1 := sum_le_sum fun s _ => hle1 s
        _ = ((Finset.univ.erase r).erase (missF t)).card := by rw [sum_const, smul_eq_mul, mul_one]
        _ = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := (mem_filter.mp ht).2; omega
  -- S_4 := T.filter (Disjoint · cA1 ∧ Disjoint · cA2) has card ≤ 1!
  let S4 := T.filter fun t => Disjoint t cA1 ∧ Disjoint t cA2
  let T1 := T \ S4
  have hS4_le1 : S4.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨t1, ht1, t2, ht2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S4.card)
    have hmem13 : ∀ v : Fin 13, v ≠ 0 → v ∉ cA1 → v ∉ cA2 → v ∈ ({3, 6, 9, 12} : Block13) := by decide
    have hsub1 : t1 ⊆ ({3, 6, 9, 12} : Block13) := fun v hv =>
      hmem13 v (fun h => ht_no0 t1 (mem_filter.mp ht1).1 (h ▸ hv))
        (Finset.disjoint_left.mp (mem_filter.mp ht1).2.1 hv)
        (Finset.disjoint_left.mp (mem_filter.mp ht1).2.2 hv)
    have hsub2 : t2 ⊆ ({3, 6, 9, 12} : Block13) := fun v hv =>
      hmem13 v (fun h => ht_no0 t2 (mem_filter.mp ht2).1 (h ▸ hv))
        (Finset.disjoint_left.mp (mem_filter.mp ht2).2.1 hv)
        (Finset.disjoint_left.mp (mem_filter.mp ht2).2.2 hv)
    have hun : (t1 ∪ t2).card ≤ 4 := (card_le_card (union_subset hsub1 hsub2)).trans (by decide)
    have hsp := card_union_add_card_inter t1 t2
    have h1c := (mem_filter.mp (mem_filter.mp ht1).1).2
    have h2c := (mem_filter.mp (mem_filter.mp ht2).1).2
    have hle1 := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 h12
    omega
  -- Every t ∈ T1 has toMask t ∈ fibTable isCls2 (missF t)!
  have hT1_in_tab : ∀ t ∈ T1, toMask t ∈ fibTable isCls2 (missF t) := fun t ht1 => by
    have ht : t ∈ T := (mem_sdiff.mp ht1).1
    have hnotS4 : ¬ (Disjoint t cA1 ∧ Disjoint t cA2) := fun h => (mem_sdiff.mp ht1).2 (mem_filter.mpr ⟨ht, h⟩)
    have ht3 : t.card = 3 := (mem_filter.mp ht).2
    have hvalid : isValidNoS4 isCls2 (toMask t) = true := by
      unfold isValidNoS4
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne]
      refine ⟨⟨pop13_toMask t ▸ ht3, ?_⟩, ?_⟩
      · intro bm hbm
        have hblk : ∃ b ∈ mkL4 L, toMask b = bm := by
          unfold bL4 at hbm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
          rcases hbm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨cB 0, hB_mem 0, toMask_canon.1 0⟩
          · exact ⟨cB 1, hB_mem 1, toMask_canon.1 1⟩
          · exact ⟨cB 2, hB_mem 2, toMask_canon.1 2⟩
          · exact ⟨cB 3, hB_mem 3, toMask_canon.1 3⟩
          · exact ⟨cA1, hA1_mem, toMask_canon.2.1⟩
          · exact ⟨cA2, hA2_mem, toMask_canon.2.2.1⟩
          · exact ⟨cA3 isCls2, hA3_mem, by cases isCls2; exact toMask_canon.2.2.2.2; exact toMask_canon.2.2.2.1⟩
        obtain ⟨b, hb4m, rfl⟩ := hblk
        rw [← toMask_inter, pop13_toMask]
        have hne : t ≠ b := fun h => by rw [h, (mem_filter.mp hb4m).2] at ht3; omega
        exact hlin t (mem_filter.mp ht).1 b (mem_filter.mp hb4m).1 hne
      · rw [← toMask_canon.2.1, ← toMask_canon.2.2.1, ← toMask_union, ← toMask_inter]
        intro h0
        have he : t ∩ (cA1 ∪ cA2) = ∅ := toMask_inj (h0.trans (by decide))
        have hdj : Disjoint t (cA1 ∪ cA2) := Finset.disjoint_iff_inter_eq_empty.mpr he
        exact hnotS4 ⟨hdj.mono_right subset_union_left, hdj.mono_right subset_union_right⟩
    obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp ht3
    -- Sort a, b, c
    have hsort : ∃ x y z : Fin 13, x.1 < y.1 ∧ y.1 < z.1 ∧ t = {x, y, z} := by
      have h12 : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (fun h => hab (Fin.ext h))
      have h13 : a.1 < c.1 ∨ c.1 < a.1 := lt_or_gt_of_ne (fun h => hac (Fin.ext h))
      have h23 : b.1 < c.1 ∨ c.1 < b.1 := lt_or_gt_of_ne (fun h => hbc (Fin.ext h))
      have hset : ∀ x y z : Fin 13, ({a, b, c} : Block13) = {x, y, z} → t = {x, y, z} := fun _ _ _ h => ht_eq.trans h
      rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23
      · exact ⟨a, b, c, h12, h23, ht_eq⟩
      · exact ⟨a, c, b, h13, h23, hset a c b (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩)⟩
      · omega
      · exact ⟨c, a, b, h13, h12, hset c a b (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩)⟩
      · exact ⟨b, a, c, h12, h13, hset b a c (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩)⟩
      · omega
      · exact ⟨b, c, a, h23, h13, hset b c a (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩)⟩
      · exact ⟨c, b, a, h23, h12, hset c b a (by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩)⟩
    obtain ⟨x, y, z, hxy, hyz, ht_xyz⟩ := hsort
    have htc : checkTableComplete isCls2 = true := by cases isCls2; exact table_complete_bool.2; exact table_complete_bool.1
    unfold checkTableComplete at htc
    have h1 := List.all_eq_true.mp htc x.1 (List.mem_range.mpr x.2)
    have h2 := List.all_eq_true.mp h1 y.1 (List.mem_range.mpr y.2)
    rw [if_neg (by omega)] at h2
    have h3 := List.all_eq_true.mp h2 z.1 (List.mem_range.mpr z.2)
    rw [if_neg (by omega)] at h3
    dsimp only at h3
    rw [← toMask_triple x y z hxy hyz, ← ht_xyz, hvalid] at h3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h3
    obtain ⟨r, _, hdisj_r, hcont⟩ := h3
    rw [← toMask_canon.1 r, toMask_disj_iff] at hdisj_r
    have hreq : r = missF t := hmiss_uniq t ht r hdisj_r
    subst hreq; exact List.contains_iff_mem.mp hcont
  -- Helper: build Fin 7 coloring of mkL3 L from S4 (↦ 4), optional v5 ∈ T1 with Disjoint v5 (cA3 isCls2) (↦ 5),
  -- and M6Colorable on T_rem = T1 \ V5!
  have hbuild : ∀ (V5 : Finset Block13), V5 ⊆ T1 → V5.card ≤ 1 →
      (∀ t ∈ V5, Disjoint t (cA3 isCls2)) →
      M6Colorable (T1 \ V5) (fun a b => (a ∩ b).Nonempty) missF →
      ∃ c3 : ↑(mkL3 L) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro V5 hV5sub hV5c hV5disj ⟨I6, hI6sub, hI6ind, hrem⟩
    let col : Block13 → Fin 7 := fun b =>
      if b = cB 0 then 0
      else if b = cB 1 then 1
      else if b = cB 2 then 2
      else if b = cB 3 then 3
      else if b = cA1 ∨ b = cA2 then 4
      else if b = cA3 isCls2 then 5
      else if b ∈ S4 then 4
      else if b ∈ V5 then 5
      else if b ∈ I6 then 6
      else ⟨(missF b).1, by omega⟩
    have hc4_ne : ∀ t ∈ T, t ≠ cB 0 ∧ t ≠ cB 1 ∧ t ≠ cB 2 ∧ t ≠ cB 3 ∧ t ≠ cA1 ∧ t ≠ cA2 ∧ t ≠ cA3 isCls2 := fun t ht => by
      have ht3 := (mem_filter.mp ht).2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at ht3
      · exact absurd ht3 (by decide)
      · exact absurd ht3 (by decide)
      · exact absurd ht3 (by decide)
      · exact absurd ht3 (by decide)
      · exact absurd ht3 (by decide)
      · exact absurd ht3 (by decide)
      · cases isCls2 <;> exact absurd ht3 (by decide)
    have hcolB0 : col (cB 0) = 0 := by dsimp only [col]; exact if_pos rfl
    have hcolB1 : col (cB 1) = 1 := by dsimp only [col]; rw [if_neg (by decide), if_pos rfl]
    have hcolB2 : col (cB 2) = 2 := by dsimp only [col]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    have hcolB3 : col (cB 3) = 3 := by dsimp only [col]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    have hcolA1 : col cA1 = 4 := by dsimp only [col]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (Or.inl rfl)]
    have hcolA2 : col cA2 = 4 := by dsimp only [col]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (Or.inr rfl)]
    have hcolA3 : col (cA3 isCls2) = 5 := by
      cases isCls2 <;> dsimp only [col] <;>
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    have h4_disj_col : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b := by
      intro a ha b hb hab hne
      rw [hL4_eq] at ha hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        try (exact absurd rfl hab)
      all_goals try (exfalso; exact absurd hne (by decide))
      all_goals (simp only [hcolB0, hcolB1, hcolB2, hcolB3, hcolA1, hcolA2, hcolA3]; decide)
    have h34_disj : ∀ t ∈ T, ∀ b ∈ mkL4 L, (t ∩ b).Nonempty → col t ≠ col b := by
      intro t ht b hb hne
      have hn4 := hc4_ne t ht
      have hct : col t = if t ∈ S4 then 4 else if t ∈ V5 then 5 else if t ∈ I6 then 6 else ⟨(missF t).1, by omega⟩ := by
        simp only [col, if_neg hn4.1, if_neg hn4.2.1, if_neg hn4.2.2.1, if_neg hn4.2.2.2.1,
          if_neg (not_or.mpr ⟨hn4.2.2.2.2.1, hn4.2.2.2.2.2.1⟩), if_neg hn4.2.2.2.2.2.2]
      rw [hct]
      rw [hL4_eq] at hb; simp only [mem_insert, mem_singleton] at hb
      split_ifs with hS4 hV5 hI6
      · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [hcolB0]; decide
        · rw [hcolB1]; decide
        · rw [hcolB2]; decide
        · rw [hcolB3]; decide
        · exact absurd (Finset.not_disjoint_iff_nonempty_inter.mpr hne) (not_not.mpr (mem_filter.mp hS4).2.1)
        · exact absurd (Finset.not_disjoint_iff_nonempty_inter.mpr hne) (not_not.mpr (mem_filter.mp hS4).2.2)
        · rw [hcolA3]; decide
      · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [hcolB0]; decide
        · rw [hcolB1]; decide
        · rw [hcolB2]; decide
        · rw [hcolB3]; decide
        · rw [hcolA1]; decide
        · rw [hcolA2]; decide
        · exact absurd (Finset.not_disjoint_iff_nonempty_inter.mpr hne) (not_not.mpr (hV5disj t hV5))
      · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [hcolB0]; decide
        · rw [hcolB1]; decide
        · rw [hcolB2]; decide
        · rw [hcolB3]; decide
        · rw [hcolA1]; decide
        · rw [hcolA2]; decide
        · rw [hcolA3]; decide
      · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [hcolB0]; intro heq
          have hr : missF t = 0 := Fin.ext (by simpa using congrArg Fin.val heq)
          exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (hr ▸ hmiss_disj' t ht)
        · rw [hcolB1]; intro heq
          have hr : missF t = 1 := Fin.ext (by simpa using congrArg Fin.val heq)
          exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (hr ▸ hmiss_disj' t ht)
        · rw [hcolB2]; intro heq
          have hr : missF t = 2 := Fin.ext (by simpa using congrArg Fin.val heq)
          exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (hr ▸ hmiss_disj' t ht)
        · rw [hcolB3]; intro heq
          have hr : missF t = 3 := Fin.ext (by simpa using congrArg Fin.val heq)
          exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (hr ▸ hmiss_disj' t ht)
        · rw [hcolA1]; intro heq; have hval : (missF t).1 = 4 := by simpa using congrArg Fin.val heq
          have := (missF t).2; omega
        · rw [hcolA2]; intro heq; have hval : (missF t).1 = 4 := by simpa using congrArg Fin.val heq
          have := (missF t).2; omega
        · rw [hcolA3]; intro heq; have hval : (missF t).1 = 5 := by simpa using congrArg Fin.val heq
          have := (missF t).2; omega
    have h33_disj : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → (t1 ∩ t2).Nonempty → col t1 ≠ col t2 := by
      intro t1 ht1 t2 ht2 h12 hne
      have hn1 := hc4_ne t1 ht1; have hn2 := hc4_ne t2 ht2
      have hc1 : col t1 = if t1 ∈ S4 then 4 else if t1 ∈ V5 then 5 else if t1 ∈ I6 then 6 else ⟨(missF t1).1, by omega⟩ := by
        simp only [col, if_neg hn1.1, if_neg hn1.2.1, if_neg hn1.2.2.1, if_neg hn1.2.2.2.1,
          if_neg (not_or.mpr ⟨hn1.2.2.2.2.1, hn1.2.2.2.2.2.1⟩), if_neg hn1.2.2.2.2.2.2]
      have hc2 : col t2 = if t2 ∈ S4 then 4 else if t2 ∈ V5 then 5 else if t2 ∈ I6 then 6 else ⟨(missF t2).1, by omega⟩ := by
        simp only [col, if_neg hn2.1, if_neg hn2.2.1, if_neg hn2.2.2.1, if_neg hn2.2.2.2.1,
          if_neg (not_or.mpr ⟨hn2.2.2.2.2.1, hn2.2.2.2.2.2.1⟩), if_neg hn2.2.2.2.2.2.2]
      rw [hc1, hc2]
      by_cases h1S : t1 ∈ S4 <;> by_cases h2S : t2 ∈ S4
      · have h2le : 2 ≤ S4.card := (card_pair h12).symm.trans_le (card_le_card (insert_subset h1S (singleton_subset_iff.mpr h2S)))
        omega
      · simp only [if_pos h1S, if_neg h2S]
        split_ifs <;> first | decide | (intro h; have hval : 4 = (missF t2).1 := by simpa using congrArg Fin.val h
                                        have := (missF t2).2; omega)
      · simp only [if_neg h1S, if_pos h2S]
        split_ifs <;> first | decide | (intro h; have hval : (missF t1).1 = 4 := by simpa using congrArg Fin.val h
                                        have := (missF t1).2; omega)
      · simp only [if_neg h1S, if_neg h2S]
        by_cases h1V : t1 ∈ V5 <;> by_cases h2V : t2 ∈ V5
        · have h2le : 2 ≤ V5.card := (card_pair h12).symm.trans_le (card_le_card (insert_subset h1V (singleton_subset_iff.mpr h2V)))
          omega
        · simp only [if_pos h1V, if_neg h2V]
          split_ifs <;> first | decide | (intro h; have hval : 5 = (missF t2).1 := by simpa using congrArg Fin.val h
                                          have := (missF t2).2; omega)
        · simp only [if_neg h1V, if_pos h2V]
          split_ifs <;> first | decide | (intro h; have hval : (missF t1).1 = 5 := by simpa using congrArg Fin.val h
                                          have := (missF t1).2; omega)
        · simp only [if_neg h1V, if_neg h2V]
          by_cases h1I : t1 ∈ I6 <;> by_cases h2I : t2 ∈ I6
          · exact absurd hne (hI6ind t1 h1I t2 h2I h12)
          · simp only [if_pos h1I, if_neg h2I]; intro h; have hval : 6 = (missF t2).1 := by simpa using congrArg Fin.val h
            have := (missF t2).2; omega
          · simp only [if_neg h1I, if_pos h2I]; intro h; have hval : (missF t1).1 = 6 := by simpa using congrArg Fin.val h
            have := (missF t1).2; omega
          · simp only [if_neg h1I, if_neg h2I]; intro h
            have hm_eq : missF t1 = missF t2 := Fin.ext (by simpa using congrArg Fin.val h)
            have ht1' : t1 ∈ (T1 \ V5) \ I6 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht1, h1S⟩, h1V⟩, h1I⟩
            have ht2' : t2 ∈ (T1 \ V5) \ I6 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht2, h2S⟩, h2V⟩, h2I⟩
            exact hrem t1 ht1' t2 ht2' h12 hne hm_eq
    refine ⟨fun A => col A.1, fun A B hAB hne => ?_⟩
    have hA : A.1 ∈ mkL4 L ∨ A.1 ∈ T := by
      obtain ⟨hL, h3⟩ := mem_filter.mp A.2; have := hb4 A.1 hL
      by_cases h4 : A.1.card = 4; exact Or.inl (mem_filter.mpr ⟨hL, h4⟩); exact Or.inr (mem_filter.mpr ⟨hL, by omega⟩)
    have hB : B.1 ∈ mkL4 L ∨ B.1 ∈ T := by
      obtain ⟨hL, h3⟩ := mem_filter.mp B.2; have := hb4 B.1 hL
      by_cases h4 : B.1.card = 4; exact Or.inl (mem_filter.mpr ⟨hL, h4⟩); exact Or.inr (mem_filter.mpr ⟨hL, by omega⟩)
    have hne_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    rcases hA with hA4 | hA3 <;> rcases hB with hB4 | hB3
    · exact h4_disj_col A.1 hA4 B.1 hB4 hne_val hne
    · exact (h34_disj B.1 hB3 A.1 hA4 (by rw [Finset.inter_comm]; exact hne)).symm
    · exact h34_disj A.1 hA3 B.1 hB4 hne
    · exact h33_disj A.1 hA3 B.1 hB3 hne_val hne
  -- Now prove ¬ Has2FK4 T1!
  have hno2FK4 : ¬ Has2FK4 T1 (fun a b => (a ∩ b).Nonempty) missF := by
    rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
      hab_i, hac_i, had_i, hbc_i, hbd_i, hcd_i, hmab, hmcd⟩
    have hchk : checkNo2FK4 isCls2 = true := by cases isCls2; exact no2FK4_bool.2; exact no2FK4_bool.1
    -- Order (a,b) by toMask, (c,d) by toMask, and (missF a, missF c) by Fin.val
    have hcore : ∀ x y z w : Block13, x ∈ T1 → y ∈ T1 → z ∈ T1 → w ∈ T1 →
        toMask x < toMask y → toMask z < toMask w → (missF x).1 ≤ (missF z).1 →
        x ≠ z → x ≠ w → y ≠ z → y ≠ w →
        (x ∩ y).Nonempty → (x ∩ z).Nonempty → (x ∩ w).Nonempty →
        (y ∩ z).Nonempty → (y ∩ w).Nonempty → (z ∩ w).Nonempty →
        missF x = missF y → missF z = missF w → False := by
      intro x y z w hx hy hz hw hxy hzw hmr hxz hxw hyz hyw hxyi hxzi hxwi hyzi hywi hzwi hmxy hmzw
      unfold checkNo2FK4 at hchk
      have h1 := List.all_eq_true.mp hchk (missF x) (List.mem_finRange _)
      have h2 := List.all_eq_true.mp h1 (toMask x) (hT1_in_tab x hx)
      have h3 := List.all_eq_true.mp h2 (toMask y) (hmxy ▸ hT1_in_tab y hy)
      have hxy_c : compatM (toMask x) (toMask y) = true := (compatM_toMask_iff x y).mpr
        (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 y (mem_filter.mp (mem_sdiff.mp hy).1).1 (fun h => by rw [h] at hxy; omega))
      have hxy_a : adjM (toMask x) (toMask y) = true := (adjM_toMask_iff x y).mpr hxyi
      rw [if_neg (by simp [hxy_c, hxy_a]; omega)] at h3
      have h4 := List.all_eq_true.mp h3 (missF z) (List.mem_finRange _)
      rw [if_neg (by omega)] at h4
      have h5 := List.all_eq_true.mp h4 (toMask z) (hT1_in_tab z hz)
      have h6 := List.all_eq_true.mp h5 (toMask w) (hmzw ▸ hT1_in_tab w hw)
      have hzw_c : compatM (toMask z) (toMask w) = true := (compatM_toMask_iff z w).mpr
        (hlin z (mem_filter.mp (mem_sdiff.mp hz).1).1 w (mem_filter.mp (mem_sdiff.mp hw).1).1 (fun h => by rw [h] at hzw; omega))
      have hzw_a : adjM (toMask z) (toMask w) = true := (adjM_toMask_iff z w).mpr hzwi
      rw [if_neg (by simp [hzw_c, hzw_a]; omega)] at h6
      have hne_m : (toMask z == toMask x || toMask z == toMask y || toMask w == toMask x || toMask w == toMask y) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨⟨fun h => hxz (toMask_inj h).symm, fun h => hyz (toMask_inj h).symm⟩,
                fun h => hxw (toMask_inj h).symm⟩, fun h => hyw (toMask_inj h).symm⟩
      rw [if_neg (by simp [hne_m])] at h6
      have hc_xz := (compatM_toMask_iff x z).mpr (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 z (mem_filter.mp (mem_sdiff.mp hz).1).1 hxz)
      have ha_xz := (adjM_toMask_iff x z).mpr hxzi
      have hc_xw := (compatM_toMask_iff x w).mpr (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 w (mem_filter.mp (mem_sdiff.mp hw).1).1 hxw)
      have ha_xw := (adjM_toMask_iff x w).mpr hxwi
      have hc_yz := (compatM_toMask_iff y z).mpr (hlin y (mem_filter.mp (mem_sdiff.mp hy).1).1 z (mem_filter.mp (mem_sdiff.mp hz).1).1 hyz)
      have ha_yz := (adjM_toMask_iff y z).mpr hyzi
      have hc_yw := (compatM_toMask_iff y w).mpr (hlin y (mem_filter.mp (mem_sdiff.mp hy).1).1 w (mem_filter.mp (mem_sdiff.mp hw).1).1 hyw)
      have ha_yw := (adjM_toMask_iff y w).mpr hywi
      simp [hc_xz, ha_xz, hc_xw, ha_xw, hc_yz, ha_yz, hc_yw, ha_yw] at h6
    have hab_m : toMask a < toMask b ∨ toMask b < toMask a := lt_or_gt_of_ne fun h => hab (toMask_inj h)
    have hcd_m : toMask c < toMask d ∨ toMask d < toMask c := lt_or_gt_of_ne fun h => hcd (toMask_inj h)
    have hord_pair : ∀ x y : Block13, x ∈ T1 → y ∈ T1 → x ≠ y → (x ∩ y).Nonempty → missF x = missF y →
        ∃ p q : Block13, p ∈ T1 ∧ q ∈ T1 ∧ toMask p < toMask q ∧ (p ∩ q).Nonempty ∧ missF p = missF q ∧
        ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) := fun x y hx hy hxy hxyi hm => by
      rcases lt_or_gt_of_ne (fun h => hxy (toMask_inj h)) with h | h
      · exact ⟨x, y, hx, hy, h, hxyi, hm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y, x, hy, hx, h, by rw [Finset.inter_comm]; exact hxyi, hm.symm, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨x, y, hx, hy, hxy, hxyi, hmxy, hxy_p⟩ := hord_pair a b ha hb hab hab_i hmab
    obtain ⟨z, w, hz, hw, hzw, hzwi, hmzw, hzw_p⟩ := hord_pair c d hc hd hcd hcd_i hmcd
    have hcross_all : x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧
        (x ∩ z).Nonempty ∧ (x ∩ w).Nonempty ∧ (y ∩ z).Nonempty ∧ (y ∩ w).Nonempty := by
      rcases hxy_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzw_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hac, had, hbc, hbd, hac_i, had_i, hbc_i, hbd_i⟩
      · exact ⟨had, hac, hbd, hbc, had_i, hac_i, hbd_i, hbc_i⟩
      · exact ⟨hbc, hbd, hac, had, hbc_i, hbd_i, hac_i, had_i⟩
      · exact ⟨hbd, hbc, had, hac, hbd_i, hbc_i, had_i, hac_i⟩
    by_cases hmr : (missF x).1 ≤ (missF z).1
    · exact hcore x y z w hx hy hz hw hxy hzw hmr hcross_all.1 hcross_all.2.1 hcross_all.2.2.1 hcross_all.2.2.2.1
        hxyi hcross_all.2.2.2.2.1 hcross_all.2.2.2.2.2.1 hcross_all.2.2.2.2.2.2.1 hcross_all.2.2.2.2.2.2.2 hzwi hmxy hmzw
    · exact hcore z w x y hz hw hx hy hzw hxy (by omega)
        hcross_all.1.symm hcross_all.2.2.1.symm hcross_all.2.1.symm hcross_all.2.2.2.1.symm
        hzwi (by rw [Finset.inter_comm]; exact hcross_all.2.2.2.2.1)
        (by rw [Finset.inter_comm]; exact hcross_all.2.2.2.2.2.2.1)
        (by rw [Finset.inter_comm]; exact hcross_all.2.2.2.2.2.1)
        (by rw [Finset.inter_comm]; exact hcross_all.2.2.2.2.2.2.2) hxyi hmzw hmxy
  have hT1_le5 : T1.card ≤ 5 := (card_le_card sdiff_subset).trans hT_le5
  -- Main case split on HasSFK3 T1!
  by_cases hK3 : HasSFK3 T1 (fun a b => (a ∩ b).Nonempty) missF
  · obtain ⟨a0, ha0, b0, hb0, c0, hc0, hab0, hac0, hbc0, _, _, _, hmab0, hmbc0⟩ := hK3
    let r0 := missF a0
    let F0 := T1.filter fun t => missF t = r0
    have hF0_ge3 : 3 ≤ F0.card := by
      have hsub : ({a0, b0, c0} : Finset Block13) ⊆ F0 := insert_subset (mem_filter.mpr ⟨ha0, rfl⟩)
        (insert_subset (mem_filter.mpr ⟨hb0, hmab0.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc0, hmbc0.symm.trans hmab0.symm⟩)))
      have hc3 : ({a0, b0, c0} : Finset Block13).card = 3 := by
        rw [card_insert_of_notMem (fun h => by rcases mem_insert.mp h with h1|h2; exact hab0 h1; exact hac0 (mem_singleton.mp h2)), card_pair hbc0]
      exact hc3 ▸ card_le_card hsub
    have hF0_le5 : F0.card ≤ 5 := (card_le_card (filter_subset _ _)).trans hT1_le5
    -- Every SFK3 of T1 lies in F0!
    have hall_in_F0 : ∀ a ∈ T1, ∀ b ∈ T1, ∀ c ∈ T1, a ≠ b → a ≠ c → b ≠ c →
        missF a = missF b → missF b = missF c → missF a = r0 := by
      intro a ha b hb c hc hab hac hbc hmab hmbc
      by_contra hne
      have hdj : Disjoint ({a, b, c} : Finset Block13) F0 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hmr := (mem_filter.mp hx2).2
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact hne hmr
        · exact hne (hmab.trans hmr)
        · exact hne (hmab.trans (hmbc.trans hmr))
      have hc3 : ({a, b, c} : Finset Block13).card = 3 := by
        rw [card_insert_of_notMem (fun h => by rcases mem_insert.mp h with h1|h2; exact hab h1; exact hac (mem_singleton.mp h2)), card_pair hbc]
      have h6 : 6 ≤ (({a, b, c} : Finset Block13) ∪ F0).card := by
        rw [card_union_of_disjoint hdj, hc3]; omega
      have hsub : ({a, b, c} : Finset Block13) ∪ F0 ⊆ T1 := union_subset
        (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) (filter_subset _ _)
      have := card_le_card hsub; omega
    -- Every K3 in F0 contains a hub in hubTable isCls2 r0, and all K3s in F0 share the same hub!
    have hK3_hub : ∀ a ∈ F0, ∀ b ∈ F0, ∀ c ∈ F0, a ≠ b → a ≠ c → b ≠ c →
        (a ∩ b).Nonempty → (a ∩ c).Nonempty → (b ∩ c).Nonempty →
        ∃ h ∈ ({a, b, c} : Finset Block13), toMask h ∈ hubTable isCls2 r0 := by
      intro a ha b hb c hc hab hac hbc habi haci hbci
      have hsort : ∃ x y z : Block13, x ∈ F0 ∧ y ∈ F0 ∧ z ∈ F0 ∧
          toMask x < toMask y ∧ toMask y < toMask z ∧
          (x ∩ y).Nonempty ∧ (x ∩ z).Nonempty ∧ (y ∩ z).Nonempty ∧
          ({x, y, z} : Finset Block13) = {a, b, c} := by
        have h12 := lt_or_gt_of_ne (fun h => hab (toMask_inj h))
        have h13 := lt_or_gt_of_ne (fun h => hac (toMask_inj h))
        have h23 := lt_or_gt_of_ne (fun h => hbc (toMask_inj h))
        rcases h12 with h12|h12 <;> rcases h13 with h13|h13 <;> rcases h23 with h23|h23
        · exact ⟨a, b, c, ha, hb, hc, h12, h23, habi, haci, hbci, rfl⟩
        · exact ⟨a, c, b, ha, hc, hb, h13, h23, haci, habi, by rwa [Finset.inter_comm], by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩⟩
        · omega
        · exact ⟨c, a, b, hc, ha, hb, h13, h12, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm], habi, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩⟩
        · exact ⟨b, a, c, hb, ha, hc, h12, h13, by rwa [Finset.inter_comm], hbci, haci, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩⟩
        · omega
        · exact ⟨b, c, a, hb, hc, ha, h23, h13, hbci, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm], by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩⟩
        · exact ⟨c, b, a, hc, hb, ha, h23, h12, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm], by rwa [Finset.inter_comm], by ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩⟩
      obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxyi, hxzi, hyzi, heq⟩ := hsort
      have hchk : checkHubs isCls2 = true := by cases isCls2; exact hubs_bool.2.1; exact hubs_bool.1
      unfold checkHubs at hchk
      have hr := List.all_eq_true.mp hchk r0 (List.mem_finRange _)
      rw [Bool.and_eq_true] at hr
      have h1 := List.all_eq_true.mp hr.2 (toMask x) ((mem_filter.mp hx).2 ▸ hT1_in_tab x (mem_filter.mp hx).1)
      have h2 := List.all_eq_true.mp h1 (toMask y) ((mem_filter.mp hy).2 ▸ hT1_in_tab y (mem_filter.mp hy).1)
      have hcxy := (compatM_toMask_iff x y).mpr (hlin x (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1 y (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1 (fun h => by rw [h] at hxy; omega))
      have haxy := (adjM_toMask_iff x y).mpr hxyi
      rw [if_neg (by simp [hcxy, haxy]; omega)] at h2
      have h3 := List.all_eq_true.mp h2 (toMask z) ((mem_filter.mp hz).2 ▸ hT1_in_tab z (mem_filter.mp hz).1)
      have hcxz := (compatM_toMask_iff x z).mpr (hlin x (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1 z (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).1 (fun h => by rw [h] at hxy; omega))
      have haxz := (adjM_toMask_iff x z).mpr hxzi
      have hcyz := (compatM_toMask_iff y z).mpr (hlin y (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1 z (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).1 (fun h => by rw [h] at hyz; omega))
      have hayz := (adjM_toMask_iff y z).mpr hyzi
      rw [if_neg (by simp [hcxz, haxz, hcyz, hayz]; omega)] at h3
      simp only [Bool.or_eq_true, List.contains_iff_mem] at h3
      rcases h3 with (h | h) | h
      · exact ⟨x, heq ▸ by simp, h⟩
      · exact ⟨y, heq ▸ by simp, h⟩
      · exact ⟨z, heq ▸ by simp, h⟩
    have hhub_same : ∀ h1 b1 c1 h2 b2 c2 : Block13,
        h1 ∈ F0 → b1 ∈ F0 → c1 ∈ F0 → h2 ∈ F0 → b2 ∈ F0 → c2 ∈ F0 →
        toMask h1 ∈ hubTable isCls2 r0 → toMask h2 ∈ hubTable isCls2 r0 →
        h1 ≠ b1 → h1 ≠ c1 → b1 ≠ c1 → (h1 ∩ b1).Nonempty → (h1 ∩ c1).Nonempty → (b1 ∩ c1).Nonempty →
        h2 ≠ b2 → h2 ≠ c2 → b2 ≠ c2 → (h2 ∩ b2).Nonempty → (h2 ∩ c2).Nonempty → (b2 ∩ c2).Nonempty →
        h1 = h2 := by
      intro h1 b1 c1 h2 b2 c2 hh1 hb1 hc1 hh2 hb2 hc2 hh1m hh2m
        h1b1 h1c1 hb1c1 h1b1i h1c1i hb1c1i h2b2 h2c2 hb2c2 h2b2i h2c2i hb2c2i
      by_contra hne12
      have hcompatF0' : ∀ u ∈ F0, ∀ v ∈ F0, u ≠ v → compatM (toMask u) (toMask v) = true := fun u hu v hv huv =>
        (compatM_toMask_iff u v).mpr (hlin u (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).1
          v (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1 huv)
      -- Wait: compatM x x is false since pop13 x = 3! So check if h2 = b1 or h2 = c1 or b2/c2 = h1/b1/c1!
      -- Actually h2 ∈ F0 and b1 ∈ F0: if h2 = b1, then compatM h1 h2 = compatM h1 b1 (true), but compatM b1 h2 = compatM b1 b1 (false)!
      -- Wait: checkCompatK3SameHub checks compatM b1 h2! So if h2 = b1 it would skip!
      -- Let us handle the case where h2 ∈ {b1, c1} or h1 ∈ {b2, c2} FIRST: wait, hubTable has ONLY 1 hub per K3!
      -- Wait: if h2 = b1, then {h1, b1, c1} has TWO hubs h1, h2 — impossible since uniq_hub = True!
      -- So let's just check h2 ∈ {b1, c1} via checkHubs (or checkCompatK3SameHub with `x == y || compatM x y`)!
      have hcore : ∀ p1 q1 p2 q2 : Block13, p1 ∈ F0 → q1 ∈ F0 → p2 ∈ F0 → q2 ∈ F0 →
          toMask p1 < toMask q1 → toMask p2 < toMask q2 →
          h1 ≠ p1 → h1 ≠ q1 → (h1 ∩ p1).Nonempty → (h1 ∩ q1).Nonempty → (p1 ∩ q1).Nonempty →
          h2 ≠ p2 → h2 ≠ q2 → (h2 ∩ p2).Nonempty → (h2 ∩ q2).Nonempty → (p2 ∩ q2).Nonempty →
          False := by
        intro p1 q1 p2 q2 hp1 hq1 hp2 hq2 hpq1 hpq2 h1p1 h1q1 h1p1i h1q1i hpq1i h2p2 h2q2 h2p2i h2q2i hpq2i
        have hchk : checkCompatK3SameHub isCls2 = true := by cases isCls2; exact hubs_bool.2.2.2; exact hubs_bool.2.2.1
        unfold checkCompatK3SameHub at hchk
        have hr := List.all_eq_true.mp hchk r0 (List.mem_finRange _)
        have hh1' := List.all_eq_true.mp hr (toMask h1) hh1m
        have hp1_N : toMask p1 ∈ (fibTable isCls2 r0).filter (fun x => x != toMask h1 && compatM (toMask h1) x && adjM (toMask h1) x) := by
          rw [List.mem_filter]; refine ⟨(mem_filter.mp hp1).2 ▸ hT1_in_tab p1 (mem_filter.mp hp1).1, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨fun h => h1p1 (toMask_inj h).symm, hcompatF0' h1 hh1 p1 hp1 h1p1⟩, (adjM_toMask_iff h1 p1).mpr h1p1i⟩
        have hq1_N : toMask q1 ∈ (fibTable isCls2 r0).filter (fun x => x != toMask h1 && compatM (toMask h1) x && adjM (toMask h1) x) := by
          rw [List.mem_filter]; refine ⟨(mem_filter.mp hq1).2 ▸ hT1_in_tab q1 (mem_filter.mp hq1).1, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨fun h => h1q1 (toMask_inj h).symm, hcompatF0' h1 hh1 q1 hq1 h1q1⟩, (adjM_toMask_iff h1 q1).mpr h1q1i⟩
        have h12 := List.all_eq_true.mp (List.all_eq_true.mp hh1' (toMask p1) hp1_N) (toMask q1) hq1_N
        have hcpq1 := hcompatF0' p1 hp1 q1 hq1 (fun h => by rw [h] at hpq1; omega)
        have hapq1 := (adjM_toMask_iff p1 q1).mpr hpq1i
        rw [if_neg (by simp [hcpq1, hapq1]; omega)] at h12
        have hh2' := List.all_eq_true.mp h12 (toMask h2) hh2m
        have hcm : ∀ u ∈ F0, ∀ v ∈ F0, (toMask u == toMask v || compatM (toMask u) (toMask v)) = true := fun u hu v hv => by
          by_cases huv : u = v; subst huv; simp; simp [hcompatF0' u hu v hv huv]
        rw [if_neg (by simp [hcm h1 hh1 h2 hh2, hcm p1 hp1 h2 hh2, hcm q1 hq1 h2 hh2]; exact fun h => hne12 (toMask_inj h).symm)] at hh2'
        have hp2_N : toMask p2 ∈ (fibTable isCls2 r0).filter (fun x => x != toMask h2 && compatM (toMask h2) x && adjM (toMask h2) x &&
            (toMask h1 == x || compatM (toMask h1) x) && (toMask p1 == x || compatM (toMask p1) x) && (toMask q1 == x || compatM (toMask q1) x)) := by
          rw [List.mem_filter]; refine ⟨(mem_filter.mp hp2).2 ▸ hT1_in_tab p2 (mem_filter.mp hp2).1, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨⟨⟨⟨fun h => h2p2 (toMask_inj h).symm, hcompatF0' h2 hh2 p2 hp2 h2p2⟩, (adjM_toMask_iff h2 p2).mpr h2p2i⟩,
            hcm h1 hh1 p2 hp2⟩, hcm p1 hp1 p2 hp2⟩, hcm q1 hq1 p2 hp2⟩
        have hq2_N : toMask q2 ∈ (fibTable isCls2 r0).filter (fun x => x != toMask h2 && compatM (toMask h2) x && adjM (toMask h2) x &&
            (toMask h1 == x || compatM (toMask h1) x) && (toMask p1 == x || compatM (toMask p1) x) && (toMask q1 == x || compatM (toMask q1) x)) := by
          rw [List.mem_filter]; refine ⟨(mem_filter.mp hq2).2 ▸ hT1_in_tab q2 (mem_filter.mp hq2).1, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨⟨⟨⟨fun h => h2q2 (toMask_inj h).symm, hcompatF0' h2 hh2 q2 hq2 h2q2⟩, (adjM_toMask_iff h2 q2).mpr h2q2i⟩,
            hcm h1 hh1 q2 hq2⟩, hcm p1 hp1 q2 hq2⟩, hcm q1 hq1 q2 hq2⟩
        have h22 := List.all_eq_true.mp (List.all_eq_true.mp hh2' (toMask p2) hp2_N) (toMask q2) hq2_N
        have hcpq2 := hcompatF0' p2 hp2 q2 hq2 (fun h => by rw [h] at hpq2; omega)
        have hapq2 := (adjM_toMask_iff p2 q2).mpr hpq2i
        rw [if_neg (by omega)] at h22
        simp [hcpq2, hapq2] at h22
      rcases lt_or_gt_of_ne (fun h => hb1c1 (toMask_inj h)) with h1o | h1o <;>
      rcases lt_or_gt_of_ne (fun h => hb2c2 (toMask_inj h)) with h2o | h2o
      · exact hcore b1 c1 b2 c2 hb1 hc1 hb2 hc2 h1o h2o h1b1 h1c1 h1b1i h1c1i hb1c1i h2b2 h2c2 h2b2i h2c2i hb2c2i
      · exact hcore b1 c1 c2 b2 hb1 hc1 hc2 hb2 h1o h2o h1b1 h1c1 h1b1i h1c1i hb1c1i h2c2 h2b2 h2c2i h2b2i (by rwa [Finset.inter_comm])
      · exact hcore c1 b1 b2 c2 hc1 hb1 hb2 hc2 h1o h2o h1c1 h1b1 h1c1i h1b1i (by rwa [Finset.inter_comm]) h2b2 h2c2 h2b2i h2c2i hb2c2i
      · exact hcore c1 b1 c2 b2 hc1 hb1 hc2 hb2 h1o h2o h1c1 h1b1 h1c1i h1b1i (by rwa [Finset.inter_comm]) h2c2 h2b2 h2c2i h2b2i (by rwa [Finset.inter_comm])
    have ha0F : a0 ∈ F0 := mem_filter.mpr ⟨ha0, rfl⟩
    have hb0F : b0 ∈ F0 := mem_filter.mpr ⟨hb0, hmab0.symm⟩
    have hc0F : c0 ∈ F0 := mem_filter.mpr ⟨hc0, hmbc0.symm.trans hmab0.symm⟩
    obtain ⟨v5, hv5_in0, hv5_hub⟩ := hK3_hub a0 ha0F b0 hb0F c0 hc0F hab0 hac0 hbc0
      (by assumption) (by assumption) (by assumption)
    have hv5_tri0 : v5 ∈ F0 ∧ ∃ p0 q0 : Block13, p0 ∈ F0 ∧ q0 ∈ F0 ∧ v5 ≠ p0 ∧ v5 ≠ q0 ∧ p0 ≠ q0 ∧
        (v5 ∩ p0).Nonempty ∧ (v5 ∩ q0).Nonempty ∧ (p0 ∩ q0).Nonempty := by
      simp only [mem_insert, mem_singleton] at hv5_in0
      rcases hv5_in0 with rfl | rfl | rfl
      · exact ⟨ha0F, b0, c0, hb0F, hc0F, hab0, hac0, hbc0, by assumption, by assumption, by assumption⟩
      · exact ⟨hb0F, a0, c0, ha0F, hc0F, hab0.symm, hbc0, hac0, by rw [Finset.inter_comm]; assumption, by assumption, by assumption⟩
      · exact ⟨hc0F, a0, b0, ha0F, hb0F, hac0.symm, hbc0.symm, hab0, by rw [Finset.inter_comm]; assumption, by rw [Finset.inter_comm]; assumption, by assumption⟩
    obtain ⟨hv5F0, p0, q0, hp0F, hq0F, hv5p0, hv5q0, hp0q0, hv5p0i, hv5q0i, hp0q0i⟩ := hv5_tri0
    have hv5T1 : v5 ∈ T1 := (mem_filter.mp hv5F0).1
    have hv5_disjA3 : Disjoint v5 (cA3 isCls2) := by
      have hchk : checkHubs isCls2 = true := by cases isCls2; exact hubs_bool.2.1; exact hubs_bool.1
      unfold checkHubs at hchk
      have hr := List.all_eq_true.mp hchk r0 (List.mem_finRange _)
      rw [Bool.and_eq_true] at hr
      have hv5_can5 : can5M isCls2 (toMask v5) = true := List.all_eq_true.mp hr.1 (toMask v5) hv5_hub
      unfold can5M at hv5_can5
      have hmA3 : toMask (cA3 isCls2) = maskA3 isCls2 := by cases isCls2; exact toMask_canon.2.2.2.2; exact toMask_canon.2.2.2.1
      rw [← hmA3, toMask_disj_iff] at hv5_can5; exact hv5_can5
    refine hbuild {v5} (singleton_subset_iff.mpr hv5T1) (by rw [card_singleton])
      (fun t ht => (mem_singleton.mp ht) ▸ hv5_disjA3) ?_
    have hrem4 : (T1 \ {v5}).card ≤ 4 := by
      have hsp := card_sdiff_add_card_inter T1 {v5}
      rw [Finset.inter_eq_right.mpr (singleton_subset_iff.mpr hv5T1), card_singleton] at hsp; omega
    refine m6_of_card_le_4 (T1 \ {v5}).card hrem4 (T1 \ {v5}) (fun a b => (a ∩ b).Nonempty)
      (fun _ _ h => by rwa [Finset.inter_comm]) missF rfl ?_ ?_
    · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, habi, haci, hbci, hmab, hmbc⟩
      have haT1 := (mem_sdiff.mp ha).1; have hbT1 := (mem_sdiff.mp hb).1; have hcT1 := (mem_sdiff.mp hc).1
      have hma : missF a = r0 := hall_in_F0 a haT1 b hbT1 c hcT1 hab hac hbc hmab hmbc
      have haF : a ∈ F0 := mem_filter.mpr ⟨haT1, hma⟩
      have hbF : b ∈ F0 := mem_filter.mpr ⟨hbT1, hmab.symm.trans hma⟩
      have hcF : c ∈ F0 := mem_filter.mpr ⟨hcT1, hmbc.symm.trans (hmab.symm.trans hma)⟩
      obtain ⟨h2, hh2_in, hh2_hub⟩ := hK3_hub a haF b hbF c hcF hab hac hbc habi haci hbci
      simp only [mem_insert, mem_singleton] at hh2_in
      rcases hh2_in with rfl | rfl | rfl
      · have heq := hhub_same v5 p0 q0 h2 b c hv5F0 hp0F hq0F haF hbF hcF hv5_hub hh2_hub
          hv5p0 hv5q0 hp0q0 hv5p0i hv5q0i hp0q0i hab hac hbc habi haci hbci
        exact (mem_sdiff.mp ha).2 (mem_singleton.mpr heq.symm)
      · have heq := hhub_same v5 p0 q0 h2 a c hv5F0 hp0F hq0F hbF haF hcF hv5_hub hh2_hub
          hv5p0 hv5q0 hp0q0 hv5p0i hv5q0i hp0q0i hab.symm hbc hac (by rwa [Finset.inter_comm]) hbci haci
        exact (mem_sdiff.mp hb).2 (mem_singleton.mpr heq.symm)
      · have heq := hhub_same v5 p0 q0 h2 a b hv5F0 hp0F hq0F hcF haF hbF hv5_hub hh2_hub
          hv5p0 hv5q0 hp0q0 hv5p0i hv5q0i hp0q0i hac.symm hbc.symm hab (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm]) habi
        exact (mem_sdiff.mp hc).2 (mem_singleton.mpr heq.symm)
    · rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact hno2FK4 ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, c, (mem_sdiff.mp hc).1, d, (mem_sdiff.mp hd).1,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · -- ¬ HasSFK3 T1!
    by_cases h4 : T1.card ≤ 4
    · refine hbuild ∅ (empty_subset _) (by simp) (fun _ h => absurd h (notMem_empty _)) ?_
      rw [sdiff_empty]
      exact m6_of_card_le_4 T1.card h4 T1 (fun a b => (a ∩ b).Nonempty)
        (fun _ _ h => by rwa [Finset.inter_comm]) missF rfl hK3 hno2FK4
    · by_cases hex5 : ∃ v5 ∈ T1, Disjoint v5 (cA3 isCls2)
      · obtain ⟨v5, hv5T1, hv5disj⟩ := hex5
        refine hbuild {v5} (singleton_subset_iff.mpr hv5T1) (by rw [card_singleton])
          (fun t ht => (mem_singleton.mp ht) ▸ hv5disj) ?_
        have hrem4 : (T1 \ {v5}).card ≤ 4 := by
          have hsp := card_sdiff_add_card_inter T1 {v5}
          rw [Finset.inter_eq_right.mpr (singleton_subset_iff.mpr hv5T1), card_singleton] at hsp; omega
        exact m6_of_card_le_4 (T1 \ {v5}).card hrem4 (T1 \ {v5}) (fun a b => (a ∩ b).Nonempty)
          (fun _ _ h => by rwa [Finset.inter_comm]) missF rfl
          (by rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4', h5', h6', h7, h8⟩
              exact hK3 ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, c, (mem_sdiff.mp hc).1, h1, h2, h3, h4', h5', h6', h7, h8⟩)
          (by rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14⟩
              exact hno2FK4 ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, c, (mem_sdiff.mp hc).1, d, (mem_sdiff.mp hd).1,
                h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14⟩)
      · -- Every t ∈ T1 hits cA3 isCls2 ⇒ toMask t ∈ s0Table isCls2 (missF t)!
        have hT1_in_s0 : ∀ t ∈ T1, toMask t ∈ s0Table isCls2 (missF t) := fun t ht => by
          unfold s0Table; rw [List.mem_filter]
          refine ⟨hT1_in_tab t ht, ?_⟩
          have hnd : ¬ Disjoint t (cA3 isCls2) := fun h => hex5 ⟨t, ht, h⟩
          have hmA3 : toMask (cA3 isCls2) = maskA3 isCls2 := by cases isCls2; exact toMask_canon.2.2.2.2; exact toMask_canon.2.2.2.1
          unfold can5M
          cases h : (toMask t &&& maskA3 isCls2 == 0)
          · rfl
          · rw [← hmA3, toMask_disj_iff] at h; exact absurd h hnd
        refine hbuild ∅ (empty_subset _) (by simp) (fun _ h => absurd h (notMem_empty _)) ?_
        rw [sdiff_empty]
        refine m6_of_card_le_5 T1 (fun a b => (a ∩ b).Nonempty)
          (fun _ _ h => by rwa [Finset.inter_comm]) missF hT1_le5 hK3 hno2FK4 ?_ ?_
        · -- ¬ HasSFC5 T1: extract 5-cycle a-b-c-d-e-a and apply s0NoC5_bool!
          rintro ⟨h5, hall_m, hdeg2⟩
          have hdeg2' : ∀ u ∈ T1, (T1.filter fun v => v ≠ u ∧ (u ∩ v).Nonempty).card = 2 := fun u hu => by
            convert hdeg2 u hu
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
          let r0 := missF a
          obtain ⟨b, e, hbe, hNa⟩ := Finset.card_eq_two.mp (hdeg2' a ha)
          have hb_N : b ∈ T1.filter (fun v => v ≠ a ∧ (a ∩ v).Nonempty) := hNa.symm ▸ by simp
          have he_N : e ∈ T1.filter (fun v => v ≠ a ∧ (a ∩ v).Nonempty) := hNa.symm ▸ by simp
          obtain ⟨hb, hba, habi⟩ := mem_filter.mp hb_N
          obtain ⟨he, hea, haei⟩ := mem_filter.mp he_N
          have hnbe : ¬ (b ∩ e).Nonempty := fun h => hK3 ⟨a, ha, b, hb, e, he, hba.symm, hea.symm, hbe, habi, haei, h, hall_m a ha b hb, hall_m b hb e he⟩
          have ha_Nb : a ∈ T1.filter (fun v => v ≠ b ∧ (b ∩ v).Nonempty) := mem_filter.mpr ⟨ha, hba.symm, by rwa [Finset.inter_comm]⟩
          have hNb_er : ((T1.filter (fun v => v ≠ b ∧ (b ∩ v).Nonempty)).erase a).card = 1 := by
            rw [card_erase_of_mem ha_Nb, hdeg2' b hb]
          obtain ⟨c, hNc⟩ := Finset.card_eq_one.mp hNb_er
          have hc_Nb : c ∈ (T1.filter (fun v => v ≠ b ∧ (b ∩ v).Nonempty)).erase a := hNc.symm ▸ mem_singleton_self c
          obtain ⟨hca, hc_Nb'⟩ := mem_erase.mp hc_Nb
          obtain ⟨hc, hcb, hbci⟩ := mem_filter.mp hc_Nb'
          have hce : c ≠ e := fun h => hnbe (h ▸ hbci)
          have hNb_eq : T1.filter (fun v => v ≠ b ∧ (b ∩ v).Nonempty) = {a, c} := by
            rw [← insert_erase ha_Nb, hNc]
          have h4sub : ({a, b, c, e} : Finset Block13) ⊆ T1 :=
            insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he)))
          have h4c : ({a, b, c, e} : Finset Block13).card = 4 := by
            rw [card_insert_of_notMem (by simp [hba.symm, hca.symm, hea.symm]),
              card_insert_of_notMem (by simp [hcb.symm, hbe]), card_pair hce]
          have hrem1 : (T1 \ {a, b, c, e}).card = 1 := by
            have hsp := card_sdiff_add_card_inter T1 {a, b, c, e}
            rw [Finset.inter_eq_right.mpr h4sub, h4c, h5] at hsp; omega
          obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem1
          have hd_mem := hd_eq.symm ▸ mem_singleton_self d
          obtain ⟨hd, hdn⟩ := mem_sdiff.mp hd_mem
          simp only [mem_insert, mem_singleton, not_or] at hdn
          obtain ⟨hda, hdb, hdc, hde⟩ := hdn
          have hT1_eq : T1 = {a, b, c, d, e} := by
            ext u; constructor
            · intro hu
              by_cases h4 : u ∈ ({a, b, c, e} : Finset Block13)
              · simp only [mem_insert, mem_singleton] at h4 ⊢; rcases h4 with rfl|rfl|rfl|rfl <;> simp
              · have hud : u = d := mem_singleton.mp (hd_eq ▸ mem_sdiff.mpr ⟨hu, h4⟩)
                simp [hud]
            · intro hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl|rfl|rfl|rfl|rfl <;> assumption
          have hNd_sub : T1.filter (fun v => v ≠ d ∧ (d ∩ v).Nonempty) ⊆ {c, e} := by
            intro v hv
            obtain ⟨hvT, hvd, hdvi⟩ := mem_filter.mp hv
            rw [hT1_eq] at hvT; simp only [mem_insert, mem_singleton] at hvT
            rcases hvT with rfl | rfl | rfl | rfl | rfl
            · have : d ∈ ({b, e} : Finset Block13) := hNa ▸ mem_filter.mpr ⟨hd, hda, by rwa [Finset.inter_comm]⟩
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact absurd h hdb; exact absurd h hde
            · have : d ∈ ({a, c} : Finset Block13) := hNb_eq ▸ mem_filter.mpr ⟨hd, hdb, by rwa [Finset.inter_comm]⟩
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact absurd h hda; exact absurd h hdc
            · simp
            · exact absurd rfl hvd
            · simp
          have hNd_eq : T1.filter (fun v => v ≠ d ∧ (d ∩ v).Nonempty) = {c, e} :=
            eq_of_subset_of_card_le hNd_sub (by rw [card_pair hce, hdeg2' d hd])
          have hcdi : (c ∩ d).Nonempty := by
            have := (mem_filter.mp (hNd_eq.symm ▸ mem_insert_self c {e})).2.2; rwa [Finset.inter_comm]
          have hdei : (d ∩ e).Nonempty := (mem_filter.mp (hNd_eq.symm ▸ mem_insert_of_mem (mem_singleton_self e))).2.2
          have hcm : ∀ u ∈ T1, ∀ v ∈ T1, u ≠ v → compatM (toMask u) (toMask v) = true := fun u hu v hv huv =>
            (compatM_toMask_iff u v).mpr (hlin u (mem_filter.mp (mem_sdiff.mp hu).1).1 v (mem_filter.mp (mem_sdiff.mp hv).1).1 huv)
          have hne_m : ∀ u v : Block13, u ≠ v → (toMask u != toMask v) = true := fun u v huv =>
            bne_iff_ne.mpr fun h => huv (toMask_inj h)
          have hin : ∀ u ∈ T1, toMask u ∈ s0Table isCls2 r0 := fun u hu => by
            dsimp only [r0]; rw [← hall_m u hu a ha]; exact hT1_in_s0 u hu
          have hchk : checkS0NoC5 isCls2 = true := by cases isCls2; exact s0NoC5_bool.2; exact s0NoC5_bool.1
          unfold checkS0NoC5 at hchk
          have hr := List.all_eq_true.mp hchk r0 (List.mem_finRange _)
          have ha' := List.all_eq_true.mp hr (toMask a) (hin a ha)
          have hb' := List.all_eq_true.mp ha' (toMask b) (by
            rw [List.mem_filter]; exact ⟨hin b hb, by simp [hne_m b a hba, hcm a ha b hb hba.symm, (adjM_toMask_iff a b).mpr habi]⟩)
          have hc' := List.all_eq_true.mp hb' (toMask c) (by
            rw [List.mem_filter]; exact ⟨hin c hc, by simp [hne_m c a hca, hne_m c b hcb,
              hcm a ha c hc hca.symm, hcm b hb c hc hcb.symm, (adjM_toMask_iff b c).mpr hbci]⟩)
          have hd' := List.all_eq_true.mp hc' (toMask d) (by
            rw [List.mem_filter]; exact ⟨hin d hd, by simp [hne_m d a hda, hne_m d b hdb, hne_m d c hdc,
              hcm a ha d hd (Ne.symm hda), hcm b hb d hd (Ne.symm hdb), hcm c hc d hd (Ne.symm hdc), (adjM_toMask_iff c d).mpr hcdi]⟩)
          have he' := List.all_eq_true.mp hd' (toMask e) (by
            rw [List.mem_filter]; exact ⟨hin e he, by simp [hne_m e a hea, hne_m e b hbe.symm, hne_m e c hce.symm, hne_m e d (Ne.symm hde),
              hcm a ha e he hea.symm, hcm b hb e he hbe, hcm c hc e he hce, hcm d hd e he hde, (adjM_toMask_iff d e).mpr hdei]⟩)
          have heai : adjM (toMask e) (toMask a) = true := (adjM_toMask_iff e a).mpr (by rwa [Finset.inter_comm])
          rw [heai] at he'; exact absurd he' (by decide)
        · -- ¬ Has2FApex T1
          rintro ⟨b, hb, a, ha, c, hc, d, hd, e, he, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
            hmab, hmcb, hmde, hmdb, hab_i, hcb_i, hnac, hdb_i, heb_i, hde_i, had_i, hce_i⟩
          have hchk : checkS0NoApex isCls2 = true := by cases isCls2; exact s0NoApex_bool.2; exact s0NoApex_bool.1
          have hcore : ∀ x y p q : Block13, x ∈ T1 → y ∈ T1 → p ∈ T1 → q ∈ T1 →
              toMask x < toMask y → x ≠ b → y ≠ b → p ≠ b → q ≠ b → p ≠ q →
              x ≠ p → x ≠ q → y ≠ p → y ≠ q →
              missF x = missF b → missF y = missF b → missF p = missF q → missF p ≠ missF b →
              (x ∩ b).Nonempty → (y ∩ b).Nonempty → ¬ (x ∩ y).Nonempty →
              (p ∩ b).Nonempty → (q ∩ b).Nonempty → (p ∩ q).Nonempty →
              (x ∩ p).Nonempty → (y ∩ q).Nonempty → False := by
            intro x y p q hx hy hp hq hxy hxb hyb hpb hqb hpq hxp hxq hyp hyq hmx hmy hmpq hmpb
              hxb_i hyb_i hnxy hpb_i hqb_i hpq_i hxp_i hyq_i
            unfold checkS0NoApex at hchk
            have h1 := List.all_eq_true.mp hchk (missF b) (List.mem_finRange _)
            have h2 := List.all_eq_true.mp h1 (toMask b) (hT1_in_s0 b hb)
            have hmx_N : toMask x ∈ (s0Table isCls2 (missF b)).filter (fun z => z != toMask b && compatM z (toMask b) && adjM z (toMask b)) := by
              rw [List.mem_filter]; refine ⟨hmx ▸ hT1_in_s0 x hx, ?_⟩
              simp only [Bool.and_eq_true, bne_iff_ne]
              exact ⟨⟨fun h => hxb (toMask_inj h), (compatM_toMask_iff x b).mpr (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 b (mem_filter.mp (mem_sdiff.mp hb).1).1 hxb)⟩,
                (adjM_toMask_iff x b).mpr hxb_i⟩
            have hmy_N : toMask y ∈ (s0Table isCls2 (missF b)).filter (fun z => z != toMask b && compatM z (toMask b) && adjM z (toMask b)) := by
              rw [List.mem_filter]; refine ⟨hmy ▸ hT1_in_s0 y hy, ?_⟩
              simp only [Bool.and_eq_true, bne_iff_ne]
              exact ⟨⟨fun h => hyb (toMask_inj h), (compatM_toMask_iff y b).mpr (hlin y (mem_filter.mp (mem_sdiff.mp hy).1).1 b (mem_filter.mp (mem_sdiff.mp hb).1).1 hyb)⟩,
                (adjM_toMask_iff y b).mpr hyb_i⟩
            have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 (toMask x) hmx_N) (toMask y) hmy_N
            have hnxy_b : adjM (toMask x) (toMask y) = false := by
              cases h : adjM (toMask x) (toMask y); rfl; exact absurd ((adjM_toMask_iff x y).mp h) hnxy
            have hc_xy : compatM (toMask x) (toMask y) = true := (compatM_toMask_iff x y).mpr
              (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 y (mem_filter.mp (mem_sdiff.mp hy).1).1 (fun h => by rw [h] at hxy; omega))
            rw [if_neg (by simp [hnxy_b, hc_xy]; omega)] at h3
            have h4 := List.all_eq_true.mp h3 (missF p) (List.mem_finRange _)
            rw [if_neg (by simp [hmpb])] at h4
            have hmp_F : toMask p ∈ (s0Table isCls2 (missF p)).filter (fun z => compatM z (toMask b) && adjM z (toMask b)) := by
              rw [List.mem_filter]; refine ⟨hT1_in_s0 p hp, ?_⟩
              simp only [Bool.and_eq_true]
              exact ⟨(compatM_toMask_iff p b).mpr (hlin p (mem_filter.mp (mem_sdiff.mp hp).1).1 b (mem_filter.mp (mem_sdiff.mp hb).1).1 hpb),
                (adjM_toMask_iff p b).mpr hpb_i⟩
            have hmq_F : toMask q ∈ (s0Table isCls2 (missF p)).filter (fun z => compatM z (toMask b) && adjM z (toMask b)) := by
              rw [List.mem_filter]; refine ⟨hmpq ▸ hT1_in_s0 q hq, ?_⟩
              simp only [Bool.and_eq_true]
              exact ⟨(compatM_toMask_iff q b).mpr (hlin q (mem_filter.mp (mem_sdiff.mp hq).1).1 b (mem_filter.mp (mem_sdiff.mp hb).1).1 hqb),
                (adjM_toMask_iff q b).mpr hqb_i⟩
            have h5 := List.all_eq_true.mp (List.all_eq_true.mp h4 (toMask p) hmp_F) (toMask q) hmq_F
            have hc_pq := (compatM_toMask_iff p q).mpr (hlin p (mem_filter.mp (mem_sdiff.mp hp).1).1 q (mem_filter.mp (mem_sdiff.mp hq).1).1 hpq)
            have ha_pq := (adjM_toMask_iff p q).mpr hpq_i
            rw [if_neg (by simp [hc_pq, ha_pq]; exact fun h => hpq (toMask_inj h))] at h5
            have hc_xp := (compatM_toMask_iff x p).mpr (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 p (mem_filter.mp (mem_sdiff.mp hp).1).1 hxp)
            have ha_xp := (adjM_toMask_iff x p).mpr hxp_i
            have hc_xq := (compatM_toMask_iff x q).mpr (hlin x (mem_filter.mp (mem_sdiff.mp hx).1).1 q (mem_filter.mp (mem_sdiff.mp hq).1).1 hxq)
            have hc_yp := (compatM_toMask_iff y p).mpr (hlin y (mem_filter.mp (mem_sdiff.mp hy).1).1 p (mem_filter.mp (mem_sdiff.mp hp).1).1 hyp)
            have hc_yq := (compatM_toMask_iff y q).mpr (hlin y (mem_filter.mp (mem_sdiff.mp hy).1).1 q (mem_filter.mp (mem_sdiff.mp hq).1).1 hyq)
            have ha_yq := (adjM_toMask_iff y q).mpr hyq_i
            simp [hc_xp, ha_xp, hc_xq, hc_yp, hc_yq, ha_yq] at h5
          rcases lt_or_gt_of_ne (fun h => hac (toMask_inj h)) with hlt | hgt
          · exact hcore a c d e ha hc hd he hlt hab hbc.symm hbd.symm hbe.symm hde had hae hcd hce
              hmab hmcb hmde hmdb hab_i hcb_i hnac hdb_i heb_i hde_i had_i hce_i
          · exact hcore c a e d hc ha he hd hgt hbc.symm hab hbe.symm hbd.symm hde.symm hce hcd hae had
              hmcb hmab hmde.symm (fun h => hmdb (hmde.trans h)) hcb_i hab_i (fun h => hnac (by dsimp only; rw [Finset.inter_comm]; exact h))
              heb_i hdb_i (by rw [Finset.inter_comm]; exact hde_i) hce_i had_i

/- Part 5: Explicit bijection `φ : Fin 13 ≃ Fin 13` mapping `L_4` (`k4 = 1, |P| ≤ 2`) to `cls2` / `cls3`. -/

private lemma exists_canon_iso (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hP_le2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card ≤ 2)
    (hk4_1 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 1) :
    ∃ (isCls2 : Bool) (φ : Fin 13 ≃ Fin 13),
      (mkL4 L).image (fun b => b.image φ) = {cB 0, cB 1, cB 2, cB 3, cA1, cA2, cA3 isCls2} := by
  obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hk4_1
  have hv4_in : v4 ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v = 4) := hv4_eq.symm ▸ mem_singleton_self v4
  have hv4_d4 : mkD4 L v4 = 4 := (mem_filter.mp hv4_in).2
  have hv4_uniq : ∀ v : Fin 13, mkD4 L v = 4 → v = v4 := fun v hv =>
    mem_singleton.mp (hv4_eq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩)
  let Bstar := (mkL4 L).filter fun b => v4 ∈ b
  let L4' := (mkL4 L) \ Bstar
  have hBstar_4 : Bstar.card = 4 := by
    have heq : Bstar = L.filter fun b => b.card = 4 ∧ v4 ∈ b := by
      ext b; simp only [Bstar, mkL4, mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]; exact hv4_d4
  have hL4'_3 : L4'.card = 3 := by
    have hsp := card_sdiff_add_card_inter (mkL4 L) Bstar
    rw [Finset.inter_eq_right.mpr (filter_subset _ _), hn4, hBstar_4] at hsp
    have hsp' : L4'.card + 4 = 7 := hsp
    omega
  have hBstar_cov : Bstar.biUnion (fun b => b.erase v4) = Finset.univ.erase v4 := by
    have hsub : Bstar.biUnion (fun b => b.erase v4) ⊆ Finset.univ.erase v4 := by
      intro v hv; obtain ⟨b, _, hvb⟩ := mem_biUnion.mp hv
      exact mem_erase.mpr ⟨(mem_erase.mp hvb).1, mem_univ v⟩
    have hdj : (Bstar : Set Block13).PairwiseDisjoint (fun b => b.erase v4) := by
      intro b1 hb1 b2 hb2 h12
      rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
      have hsub2 : ({v4, v} : Block13) ⊆ b1 ∩ b2 := insert_subset
        (mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have h2c := (card_pair (mem_erase.mp h1).1.symm).symm.trans_le (card_le_card hsub2)
      have h1c := hlin b1 (mem_filter.mp (mem_filter.mp hb1).1).1 b2 (mem_filter.mp (mem_filter.mp hb2).1).1 h12
      omega
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_biUnion hdj, card_erase_of_mem (mem_univ v4), card_univ, Fintype.card_fin]
    have h3 : ∀ b ∈ Bstar, (b.erase v4).card = 3 := fun b hb => by
      rw [card_erase_of_mem (mem_filter.mp hb).2, (mem_filter.mp (mem_filter.mp hb).1).2]
    rw [sum_congr rfl h3, sum_const, hBstar_4, smul_eq_mul]
  -- Every A ∈ L4' hits every b ∈ Bstar in exactly 1 element (≠ v4)!
  have hL4'_hit : ∀ A ∈ L4', ∀ b ∈ Bstar, (A ∩ b.erase v4).card = 1 := by
    intro A hA b hb
    have hAL4 := (mem_sdiff.mp hA).1
    have hv4A : v4 ∉ A := fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hAL4, h⟩)
    have hne : ∀ b' ∈ Bstar, A ≠ b' := fun b' hb' h => hv4A (h ▸ (mem_filter.mp hb').2)
    have hle1 : ∀ b' ∈ Bstar, (A ∩ b'.erase v4).card ≤ 1 := fun b' hb' =>
      (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp (mem_inter.mp hx).2).2⟩)).trans
        (hlin A (mem_filter.mp hAL4).1 b' (mem_filter.mp (mem_filter.mp hb').1).1 (hne b' hb'))
    have hsum4 : ∑ b' ∈ Bstar, (A ∩ b'.erase v4).card = 4 := by
      have hdj : (Bstar : Set Block13).PairwiseDisjoint (fun b' => A ∩ b'.erase v4) := by
        intro b1 hb1 b2 hb2 h12
        rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
        have hsub2 : ({v4, v} : Block13) ⊆ b1 ∩ b2 := insert_subset
          (mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp h1).2).2, (mem_erase.mp (mem_inter.mp h2).2).2⟩))
        have h2c := (card_pair (mem_erase.mp (mem_inter.mp h1).2).1.symm).symm.trans_le (card_le_card hsub2)
        have h1c := hlin b1 (mem_filter.mp (mem_filter.mp hb1).1).1 b2 (mem_filter.mp (mem_filter.mp hb2).1).1 h12
        omega
      rw [← card_biUnion hdj]
      have heq : Bstar.biUnion (fun b' => A ∩ b'.erase v4) = A := by
        ext v; simp only [mem_biUnion, mem_inter]
        constructor
        · rintro ⟨_, _, hvA, _⟩; exact hvA
        · intro hvA
          have hvne : v ≠ v4 := fun h => hv4A (h ▸ hvA)
          obtain ⟨b', hb', hvb'⟩ := mem_biUnion.mp (hBstar_cov.symm ▸ mem_erase.mpr ⟨hvne, mem_univ v⟩)
          exact ⟨b', hb', hvA, hvb'⟩
      rw [heq, (mem_filter.mp hAL4).2]
    have hsp := add_sum_erase Bstar (fun b' => (A ∩ b'.erase v4).card) hb
    have hrest : ∑ b' ∈ Bstar.erase b, (A ∩ b'.erase v4).card ≤ 3 := by
      have := sum_le_sum (s := Bstar.erase b) fun b' hb' => hle1 b' (mem_erase.mp hb').2
      rw [sum_const, card_erase_of_mem hb, hBstar_4, smul_eq_mul, mul_one] at this; exact this
    have := hle1 b hb; omega
  -- L4' = {X1, X2, X3} has a disjoint pair {A1, A2}!
  obtain ⟨X1, X2, X3, hX12, hX13, hX23, hL4'_eq⟩ := Finset.card_eq_three.mp hL4'_3
  have hX1 : X1 ∈ L4' := hL4'_eq ▸ by simp
  have hX2 : X2 ∈ L4' := hL4'_eq ▸ by simp
  have hX3 : X3 ∈ L4' := hL4'_eq ▸ by simp
  have hex_disj : ∃ A1 A2 A3 : Block13, L4' = {A1, A2, A3} ∧ A1 ≠ A2 ∧ A1 ≠ A3 ∧ A2 ≠ A3 ∧
      Disjoint A1 A2 ∧ (A3 ∩ A1).Nonempty := by
    have hhas_disj : Disjoint X1 X2 ∨ Disjoint X1 X3 ∨ Disjoint X2 X3 := by
      by_contra hno; push Not at hno
      obtain ⟨h12_i, h13_i, h23_i⟩ := hno
      have hi12 : (X1 ∩ X2).card = 1 := le_antisymm
        (hlin X1 (mem_filter.mp (mem_sdiff.mp hX1).1).1 X2 (mem_filter.mp (mem_sdiff.mp hX2).1).1 hX12)
        (Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h12_i))
      have hi13 : (X1 ∩ X3).card = 1 := le_antisymm
        (hlin X1 (mem_filter.mp (mem_sdiff.mp hX1).1).1 X3 (mem_filter.mp (mem_sdiff.mp hX3).1).1 hX13)
        (Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h13_i))
      have hi23 : (X2 ∩ X3).card = 1 := le_antisymm
        (hlin X2 (mem_filter.mp (mem_sdiff.mp hX2).1).1 X3 (mem_filter.mp (mem_sdiff.mp hX3).1).1 hX23)
        (Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h23_i))
      have htr : X1 ∩ X2 ∩ X3 = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro w hw
        have hw1 := (mem_inter.mp (mem_inter.mp hw).1).1
        have hw2 := (mem_inter.mp (mem_inter.mp hw).1).2
        have hw3 := (mem_inter.mp hw).2
        have hwne : w ≠ v4 := fun h => (mem_sdiff.mp hX1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hX1).1, h ▸ hw1⟩)
        obtain ⟨b, hbB, hwb⟩ := mem_biUnion.mp (hBstar_cov.symm ▸ mem_erase.mpr ⟨hwne, mem_univ w⟩)
        have hbL4 := (mem_filter.mp hbB).1
        have h4s : ({b, X1, X2, X3} : Finset Block13) ⊆ L.filter fun a => a.card = 4 ∧ w ∈ a := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp hbL4).1, (mem_filter.mp hbL4).2, (mem_erase.mp hwb).2⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hX1).1).1, (mem_filter.mp (mem_sdiff.mp hX1).1).2, hw1⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hX2).1).1, (mem_filter.mp (mem_sdiff.mp hX2).1).2, hw2⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hX3).1).1, (mem_filter.mp (mem_sdiff.mp hX3).1).2, hw3⟩
        have hbne : b ∉ ({X1, X2, X3} : Finset Block13) := fun h => (mem_sdiff.mp (hL4'_eq.symm ▸ h)).2 hbB
        have hc4 : ({b, X1, X2, X3} : Finset Block13).card = 4 := by
          rw [card_insert_of_notMem hbne, ← hL4'_eq, hL4'_3]
        have hd4w : 4 ≤ mkD4 L w := hc4 ▸ card_le_card h4s
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 w
        change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 3 * mkD4 L w +
          2 * (L.filter fun a => a.card = 3 ∧ w ∈ a).card = 12 at h12
        exact hwne (hv4_uniq w (by omega))
      have hun9 : (X1 ∪ X2 ∪ X3).card = 9 := by
        have h1 := card_union_add_card_inter (X1 ∪ X2) X3
        have h2 := card_union_add_card_inter X1 X2
        have h3 : ((X1 ∪ X2) ∩ X3).card = 2 := by
          rw [union_inter_distrib_right]
          have hdj12 : Disjoint (X1 ∩ X3) (X2 ∩ X3) := by
            rw [Finset.disjoint_left]; intro w h1' h2'
            have : w ∈ X1 ∩ X2 ∩ X3 := mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h1').1, (mem_inter.mp h2').1⟩, (mem_inter.mp h1').2⟩
            rw [htr] at this; exact notMem_empty w this
          rw [card_union_of_disjoint hdj12, hi13, hi23]
        have hx1c := (mem_filter.mp (mem_sdiff.mp hX1).1).2
        have hx2c := (mem_filter.mp (mem_sdiff.mp hX2).1).2
        have hx3c := (mem_filter.mp (mem_sdiff.mp hX3).1).2
        omega
      have hsubP : (Finset.univ.erase v4) \ (X1 ∪ X2 ∪ X3) ⊆ Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1 := by
        intro v hv
        obtain ⟨hve, hvn⟩ := mem_sdiff.mp hv
        refine mem_filter.mpr ⟨mem_univ v, ?_⟩
        obtain ⟨b, hbB, hvb⟩ := mem_biUnion.mp (hBstar_cov.symm ▸ hve)
        have hsub_s : (L.filter fun a => a.card = 4 ∧ v ∈ a) ⊆ {b} := fun a ha => by
          obtain ⟨haL, ha4, hva⟩ := mem_filter.mp ha
          have haL4 : a ∈ mkL4 L := mem_filter.mpr ⟨haL, ha4⟩
          by_cases haB : a ∈ Bstar
          · by_contra hne
            have hsub2 : ({v4, v} : Block13) ⊆ a ∩ b := insert_subset
              (mem_inter.mpr ⟨(mem_filter.mp haB).2, (mem_filter.mp hbB).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hva, (mem_erase.mp hvb).2⟩))
            have h2c := (card_pair (mem_erase.mp hve).1.symm).symm.trans_le (card_le_card hsub2)
            have h1c := hlin a haL b (mem_filter.mp (mem_filter.mp hbB).1).1 (fun h => hne (mem_singleton.mpr h))
            omega
          · have ha' : a ∈ ({X1, X2, X3} : Finset Block13) := hL4'_eq ▸ mem_sdiff.mpr ⟨haL4, haB⟩
            exfalso; apply hvn
            simp only [mem_insert, mem_singleton] at ha'
            rcases ha' with rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_left _ hva)
            · exact mem_union_left _ (mem_union_right _ hva)
            · exact mem_union_right _ hva
        exact (card_le_card hsub_s).trans (by rw [card_singleton])
      have hv4_notU : v4 ∉ X1 ∪ X2 ∪ X3 := fun h => by
        rcases mem_union.mp h with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · exact (mem_sdiff.mp hX1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hX1).1, h1⟩)
          · exact (mem_sdiff.mp hX2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hX2).1, h2⟩)
        · exact (mem_sdiff.mp hX3).2 (mem_filter.mpr ⟨(mem_sdiff.mp hX3).1, h3⟩)
      have hU_sub : X1 ∪ X2 ∪ X3 ⊆ Finset.univ.erase v4 := fun v hv =>
        mem_erase.mpr ⟨fun h => hv4_notU (h ▸ hv), mem_univ v⟩
      have hsp := card_sdiff_add_card_inter (Finset.univ.erase v4) (X1 ∪ X2 ∪ X3)
      rw [Finset.inter_eq_right.mpr hU_sub, hun9, card_erase_of_mem (mem_univ v4), card_univ, Fintype.card_fin] at hsp
      have hge3 := card_le_card hsubP; omega
    have hpick : ∀ P1 P2 P3 : Block13, L4' = {P1, P2, P3} → P1 ≠ P2 → P1 ≠ P3 → P2 ≠ P3 → Disjoint P1 P2 →
        ∃ A1 A2 A3 : Block13, L4' = {A1, A2, A3} ∧ A1 ≠ A2 ∧ A1 ≠ A3 ∧ A2 ≠ A3 ∧
          Disjoint A1 A2 ∧ (A3 ∩ A1).Nonempty := by
      intro P1 P2 P3 heq h12 h13 h23 hdj
      by_cases h31 : (P3 ∩ P1).Nonempty
      · exact ⟨P1, P2, P3, heq, h12, h13, h23, hdj, h31⟩
      · by_cases h32 : (P3 ∩ P2).Nonempty
        · exact ⟨P2, P1, P3, by rw [heq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩,
            h12.symm, h23, h13, hdj.symm, h32⟩
        · exfalso; apply hno34
          have hP1 : P1 ∈ L4' := heq ▸ by simp
          have hP2 : P2 ∈ L4' := heq ▸ by simp
          have hP3 : P3 ∈ L4' := heq ▸ by simp
          exact ⟨P1, (mem_filter.mp (mem_sdiff.mp hP1).1).1, P2, (mem_filter.mp (mem_sdiff.mp hP2).1).1,
            P3, (mem_filter.mp (mem_sdiff.mp hP3).1).1,
            (mem_filter.mp (mem_sdiff.mp hP1).1).2, (mem_filter.mp (mem_sdiff.mp hP2).1).2,
            (mem_filter.mp (mem_sdiff.mp hP3).1).2, hdj,
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h31)).symm,
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h32)).symm⟩
    rcases hhas_disj with h | h | h
    · exact hpick X1 X2 X3 hL4'_eq hX12 hX13 hX23 h
    · exact hpick X1 X3 X2 (by rw [hL4'_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩) hX13 hX12 hX23.symm h
    · exact hpick X2 X3 X1 (by rw [hL4'_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl)<;>simp, by rintro (rfl|rfl|rfl)<;>simp⟩) hX23 hX12.symm hX13.symm h
  obtain ⟨A1, A2, A3, hL4'_A, hA12, hA13, hA23, hdj12, hne31⟩ := hex_disj
  have hA1 : A1 ∈ L4' := hL4'_A ▸ by simp
  have hA2 : A2 ∈ L4' := hL4'_A ▸ by simp
  have hA3 : A3 ∈ L4' := hL4'_A ▸ by simp
  -- Find B0 containing the unique element of A3 ∩ A1, and order Bstar as (B0, B1, B2, B3)!
  obtain ⟨w0, hw0⟩ := hne31
  have hw0ne : w0 ≠ v4 := fun h => (mem_sdiff.mp hA1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA1).1, h ▸ (mem_inter.mp hw0).2⟩)
  obtain ⟨B0, hB0, hw0B0⟩ := mem_biUnion.mp (hBstar_cov.symm ▸ mem_erase.mpr ⟨hw0ne, mem_univ w0⟩)
  have horder_B : ∃ (isCls2 : Bool) (Bs : Fin 4 → Block13),
      Function.Injective Bs ∧ Finset.univ.image Bs = Bstar ∧ Bs 0 = B0 ∧
      (isCls2 = true → (A3 ∩ A2 ∩ Bs 1).Nonempty) ∧
      (isCls2 = false → Disjoint A3 A2) := by
    by_cases h32 : (A3 ∩ A2).Nonempty
    · obtain ⟨w1, hw1⟩ := h32
      have hw1ne : w1 ≠ v4 := fun h => (mem_sdiff.mp hA2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA2).1, h ▸ (mem_inter.mp hw1).2⟩)
      obtain ⟨B1, hB1, hw1B1⟩ := mem_biUnion.mp (hBstar_cov.symm ▸ mem_erase.mpr ⟨hw1ne, mem_univ w1⟩)
      have hB01 : B0 ≠ B1 := by
        intro h; subst h
        have hw01 : w0 ≠ w1 := fun h' => Finset.disjoint_left.mp hdj12 (mem_inter.mp hw0).2 (h' ▸ (mem_inter.mp hw1).2)
        have h2 : 2 ≤ (A3 ∩ B0.erase v4).card := (card_pair hw01).symm.trans_le
          (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hw0).1, hw0B0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, hw1B1⟩))))
        have := hL4'_hit A3 hA3 B0 hB0; omega
      have hrem2 : ((Bstar.erase B0).erase B1).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hB01.symm, hB1⟩), card_erase_of_mem hB0, hBstar_4]
      obtain ⟨B2, B3, hB23, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      let Bs : Fin 4 → Block13 := fun r => match r.1 with | 0 => B0 | 1 => B1 | 2 => B2 | _ => B3
      have himg : Finset.univ.image Bs = Bstar := by
        ext b; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; fin_cases r
          · exact hB0
          · exact hB1
          · exact (mem_erase.mp (mem_erase.mp (hrem_eq ▸ mem_insert_self B2 {B3})).2).2
          · exact (mem_erase.mp (mem_erase.mp (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self B3))).2).2
        · intro hb
          by_cases h0 : b = B0; exact ⟨0, h0.symm⟩
          by_cases h1 : b = B1; exact ⟨1, h1.symm⟩
          have hb' : b ∈ ({B2, B3} : Finset Block13) := hrem_eq ▸ mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hb⟩⟩
          rcases mem_insert.mp hb' with h2 | h3
          · exact ⟨2, h2.symm⟩
          · exact ⟨3, (mem_singleton.mp h3).symm⟩
      have hinj : Function.Injective Bs := by
        have := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin 4))) (f := Bs)).mp
          (by rw [himg, hBstar_4, card_univ, Fintype.card_fin])
        exact fun i j h => this (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) h
      exact ⟨true, Bs, hinj, himg, rfl, fun _ => ⟨w1, mem_inter.mpr ⟨hw1, (mem_erase.mp hw1B1).2⟩⟩, fun h => absurd h (by decide)⟩
    · have hrem3 : (Bstar.erase B0).card = 3 := by rw [card_erase_of_mem hB0, hBstar_4]
      obtain ⟨B1, B2, B3, _, _, _, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
      let Bs : Fin 4 → Block13 := fun r => match r.1 with | 0 => B0 | 1 => B1 | 2 => B2 | _ => B3
      have himg : Finset.univ.image Bs = Bstar := by
        ext b; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; fin_cases r
          · exact hB0
          · have h1 : B1 ∈ Bstar.erase B0 := hrem_eq.symm ▸ by simp
            exact (mem_erase.mp h1).2
          · have h2 : B2 ∈ Bstar.erase B0 := hrem_eq.symm ▸ by simp
            exact (mem_erase.mp h2).2
          · have h3 : B3 ∈ Bstar.erase B0 := hrem_eq.symm ▸ by simp
            exact (mem_erase.mp h3).2
        · intro hb
          by_cases h0 : b = B0; exact ⟨0, h0.symm⟩
          have hb' : b ∈ ({B1, B2, B3} : Finset Block13) := hrem_eq ▸ mem_erase.mpr ⟨h0, hb⟩
          simp only [mem_insert, mem_singleton] at hb'
          rcases hb' with rfl | rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hinj : Function.Injective Bs := by
        have := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin 4))) (f := Bs)).mp
          (by rw [himg, hBstar_4, card_univ, Fintype.card_fin])
        exact fun i j h => this (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) h
      exact ⟨false, Bs, hinj, himg, rfl, fun h => absurd h (by decide),
        fun _ => Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h32)⟩
  obtain ⟨isCls2, Bs, hBs_inj, hBs_img, hBs0, hA3_cls2, hA3_cls3⟩ := horder_B
  have hBs_mem : ∀ r : Fin 4, Bs r ∈ Bstar := fun r => hBs_img ▸ mem_image_of_mem Bs (mem_univ r)
  -- For each r : Fin 4, pick unique a1 r ∈ A1 ∩ (Bs r).erase v4, a2 r ∈ A2 ∩ (Bs r).erase v4, x r ∈ (Bs r).erase v4 \ {a1 r, a2 r}!
  have hex_tri : ∀ r : Fin 4, ∃ a1 a2 x : Fin 13,
      (Bs r).erase v4 = {a1, a2, x} ∧ a1 ∈ A1 ∧ a2 ∈ A2 ∧ x ∉ A1 ∧ x ∉ A2 ∧ a1 ≠ a2 ∧ a1 ≠ x ∧ a2 ≠ x := by
    intro r
    obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp (hL4'_hit A1 hA1 (Bs r) (hBs_mem r))
    obtain ⟨a2, ha2_eq⟩ := Finset.card_eq_one.mp (hL4'_hit A2 hA2 (Bs r) (hBs_mem r))
    have ha1_m := mem_inter.mp (ha1_eq.symm ▸ mem_singleton_self a1)
    have ha2_m := mem_inter.mp (ha2_eq.symm ▸ mem_singleton_self a2)
    have h12 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp hdj12 ha1_m.1 (h ▸ ha2_m.1)
    have hrem1 : ((((Bs r).erase v4).erase a1).erase a2).card = 1 := by
      have h3 : ((Bs r).erase v4).card = 3 := by
        rw [card_erase_of_mem (mem_filter.mp (hBs_mem r)).2, (mem_filter.mp (mem_filter.mp (hBs_mem r)).1).2]
      rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, ha2_m.2⟩), card_erase_of_mem ha1_m.2, h3]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem1
    have hx_er : x ∈ (((Bs r).erase v4).erase a1).erase a2 := hx_eq.symm ▸ mem_singleton_self x
    have hx2 : x ≠ a2 := (mem_erase.mp hx_er).1
    have hx1 : x ≠ a1 := (mem_erase.mp (mem_erase.mp hx_er).2).1
    have hxB : x ∈ (Bs r).erase v4 := (mem_erase.mp (mem_erase.mp hx_er).2).2
    have hxA1 : x ∉ A1 := fun h => hx1 (mem_singleton.mp (ha1_eq ▸ mem_inter.mpr ⟨h, hxB⟩))
    have hxA2 : x ∉ A2 := fun h => hx2 (mem_singleton.mp (ha2_eq ▸ mem_inter.mpr ⟨h, hxB⟩))
    refine ⟨a1, a2, x, ?_, ha1_m.1, ha2_m.1, hxA1, hxA2, h12, hx1.symm, hx2.symm⟩
    ext v; simp only [mem_insert, mem_singleton]
    constructor
    · intro hv
      by_cases h1 : v = a1; exact Or.inl h1
      by_cases h2 : v = a2; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (mem_singleton.mp (hx_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hv⟩⟩)))
    · rintro (rfl | rfl | rfl); exact ha1_m.2; exact ha2_m.2; exact hxB
  choose a1 a2 x hBs_tri ha1_A1 ha2_A2 hx_nA1 hx_nA2 ha12 ha1x ha2x using hex_tri
  -- Build inverse map ψ : Fin 13 → Fin 13 sending 0 ↦ v4, 3r+1 ↦ a1 r, 3r+2 ↦ a2 r, 3r+3 ↦ x r
  let ψ : Fin 13 → Fin 13 := fun k =>
    match k.1 with
    | 0 => v4
    | 1 => a1 0 | 2 => a2 0 | 3 => x 0
    | 4 => a1 1 | 5 => a2 1 | 6 => x 1
    | 7 => a1 2 | 8 => a2 2 | 9 => x 2
    | 10 => a1 3 | 11 => a2 3 | _ => x 3
  have hBs_disj : ∀ r1 r2 : Fin 4, r1 ≠ r2 → Disjoint ((Bs r1).erase v4) ((Bs r2).erase v4) := by
    intro r1 r2 hne
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hsub2 : ({v4, v} : Block13) ⊆ Bs r1 ∩ Bs r2 := insert_subset
      (mem_inter.mpr ⟨(mem_filter.mp (hBs_mem r1)).2, (mem_filter.mp (hBs_mem r2)).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hv1).2, (mem_erase.mp hv2).2⟩))
    have h2c := (card_pair (mem_erase.mp hv1).1.symm).symm.trans_le (card_le_card hsub2)
    have h1c := hlin (Bs r1) (mem_filter.mp (mem_filter.mp (hBs_mem r1)).1).1
      (Bs r2) (mem_filter.mp (mem_filter.mp (hBs_mem r2)).1).1 (fun h => hne (hBs_inj h))
    omega
  have hψ_surj : Function.Surjective ψ := fun v => by
    by_cases hv : v = v4
    · exact ⟨0, hv.symm⟩
    · obtain ⟨b, hbB, hvb⟩ := mem_biUnion.mp (hBstar_cov.symm ▸ mem_erase.mpr ⟨hv, mem_univ v⟩)
      obtain ⟨r, _, rfl⟩ := mem_image.mp (hBs_img.symm ▸ hbB)
      rw [hBs_tri r] at hvb; simp only [mem_insert, mem_singleton] at hvb
      fin_cases r <;> rcases hvb with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
      · exact ⟨10, rfl⟩
      · exact ⟨11, rfl⟩
      · exact ⟨12, rfl⟩
  have hψ_bij : Function.Bijective ψ := (Finite.injective_iff_surjective (f := ψ)).mpr hψ_surj |> fun hi => ⟨hi, hψ_surj⟩
  let φ : Fin 13 ≃ Fin 13 := (Equiv.ofBijective ψ hψ_bij).symm
  have hφ_ψ : ∀ k : Fin 13, φ (ψ k) = k := fun k => (Equiv.ofBijective ψ hψ_bij).symm_apply_apply k
  have hψ_φ : ∀ v : Fin 13, ψ (φ v) = v := fun v => (Equiv.ofBijective ψ hψ_bij).apply_symm_apply v
  -- Verify φ images of Bs r, A1, A2, A3!
  have himg_eq : ∀ (b c : Block13), (∀ k : Fin 13, ψ k ∈ b ↔ k ∈ c) → b.image φ = c := fun b c h => by
    ext k; simp only [mem_image]
    constructor
    · rintro ⟨v, hvb, rfl⟩; exact (h (φ v)).mp (by rwa [hψ_φ])
    · intro hk; exact ⟨ψ k, (h k).mpr hk, hφ_ψ k⟩
  have hmem_Bs : ∀ r : Fin 4, ∀ k : Fin 13, ψ k ∈ Bs r ↔ k ∈ cB r := by
    intro r k
    have hmem_er : ∀ s : Fin 4, ∀ v ∈ (Bs s).erase v4, v ∈ Bs r ↔ s = r := fun s v hv => by
      constructor
      · intro hvr; by_contra hsr
        exact Finset.disjoint_left.mp (hBs_disj s r hsr) hv (mem_erase.mpr ⟨(mem_erase.mp hv).1, hvr⟩)
      · rintro rfl; exact (mem_erase.mp hv).2
    have hv4B : v4 ∈ Bs r := (mem_filter.mp (hBs_mem r)).2
    have h1 : ∀ s : Fin 4, a1 s ∈ (Bs s).erase v4 := fun s => hBs_tri s ▸ by simp
    have h2 : ∀ s : Fin 4, a2 s ∈ (Bs s).erase v4 := fun s => hBs_tri s ▸ by simp
    have h3 : ∀ s : Fin 4, x s ∈ (Bs s).erase v4 := fun s => hBs_tri s ▸ by simp
    fin_cases r <;> fin_cases k <;> simp only [ψ] at hmem_er hv4B ⊢ <;>
      first
      | (simp only [cB, mem_insert, mem_singleton]; exact ⟨fun _ => Or.inl rfl, fun _ => hv4B⟩)
      | (rw [hmem_er _ _ (h1 _)]; decide)
      | (rw [hmem_er _ _ (h2 _)]; decide)
      | (rw [hmem_er _ _ (h3 _)]; decide)
  have hBs_im : ∀ r : Fin 4, (Bs r).image φ = cB r := fun r => himg_eq (Bs r) (cB r) (hmem_Bs r)
  have hA1_im : A1.image φ = cA1 := himg_eq A1 cA1 fun k => by
    have hv4n : v4 ∉ A1 := fun h => (mem_sdiff.mp hA1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA1).1, h⟩)
    have h2n : ∀ s : Fin 4, a2 s ∉ A1 := fun s h => Finset.disjoint_left.mp hdj12 h (ha2_A2 s)
    fin_cases k <;> dsimp only [ψ]
    · simp [hv4n, cA1]
    · simp [ha1_A1 0, cA1]
    · simp [h2n 0, cA1]
    · simp [hx_nA1 0, cA1]
    · simp [ha1_A1 1, cA1]
    · simp [h2n 1, cA1]
    · simp [hx_nA1 1, cA1]
    · simp [ha1_A1 2, cA1]
    · simp [h2n 2, cA1]
    · simp [hx_nA1 2, cA1]
    · simp [ha1_A1 3, cA1]
    · simp [h2n 3, cA1]
    · simp [hx_nA1 3, cA1]
  have hA2_im : A2.image φ = cA2 := himg_eq A2 cA2 fun k => by
    have hv4n : v4 ∉ A2 := fun h => (mem_sdiff.mp hA2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA2).1, h⟩)
    have h1n : ∀ s : Fin 4, a1 s ∉ A2 := fun s h => Finset.disjoint_left.mp hdj12 (ha1_A1 s) h
    fin_cases k <;> dsimp only [ψ]
    · simp [hv4n, cA2]
    · simp [h1n 0, cA2]
    · simp [ha2_A2 0, cA2]
    · simp [hx_nA2 0, cA2]
    · simp [h1n 1, cA2]
    · simp [ha2_A2 1, cA2]
    · simp [hx_nA2 1, cA2]
    · simp [h1n 2, cA2]
    · simp [ha2_A2 2, cA2]
    · simp [hx_nA2 2, cA2]
    · simp [h1n 3, cA2]
    · simp [ha2_A2 3, cA2]
    · simp [hx_nA2 3, cA2]
  -- Check A3 hits a1 0 (since w0 ∈ A3 ∩ A1 ∩ B0.erase v4) and for r ≥ 1:
  have hA3_a1_0 : a1 0 ∈ A3 := by
    have hw0_in : w0 ∈ A1 ∩ (Bs 0).erase v4 := mem_inter.mpr ⟨(mem_inter.mp hw0).2, hBs0 ▸ hw0B0⟩
    have ha1_in : a1 0 ∈ A1 ∩ (Bs 0).erase v4 := mem_inter.mpr ⟨ha1_A1 0, hBs_tri 0 ▸ by simp⟩
    have h1 := hL4'_hit A1 hA1 (Bs 0) (hBs_mem 0)
    have heq : w0 = a1 0 := by
      by_contra hne
      have h2 := (card_pair hne).symm.trans_le (card_le_card (insert_subset hw0_in (singleton_subset_iff.mpr ha1_in)))
      omega
    exact heq ▸ (mem_inter.mp hw0).1
  have hA3_no_a1_pos : ∀ r : Fin 4, r ≠ 0 → a1 r ∉ A3 := fun r hr h => by
    have hne : a1 0 ≠ a1 r := fun heq => Finset.disjoint_left.mp (hBs_disj 0 r hr.symm)
      (show a1 0 ∈ (Bs 0).erase v4 by rw [hBs_tri 0]; simp) (heq ▸ (show a1 r ∈ (Bs r).erase v4 by rw [hBs_tri r]; simp))
    have h2 : 2 ≤ (A3 ∩ A1).card := (card_pair hne).symm.trans_le (card_le_card (insert_subset
      (mem_inter.mpr ⟨hA3_a1_0, ha1_A1 0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, ha1_A1 r⟩))))
    have := hlin A3 (mem_filter.mp (mem_sdiff.mp hA3).1).1 A1 (mem_filter.mp (mem_sdiff.mp hA1).1).1 hA13.symm
    omega
  have hA3_uniq_r : ∀ r : Fin 4, ∀ u v : Fin 13, u ∈ (Bs r).erase v4 → v ∈ (Bs r).erase v4 →
      u ∈ A3 → v ∈ A3 → u = v := fun r u v hu hv hu3 hv3 => by
    by_contra hne
    have h2 := (card_pair hne).symm.trans_le (card_le_card (insert_subset
      (mem_inter.mpr ⟨hu3, hu⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv3, hv⟩))))
    have := hL4'_hit A3 hA3 (Bs r) (hBs_mem r); omega
  have hA3_hit_r : ∀ r : Fin 4, a1 r ∈ A3 ∨ a2 r ∈ A3 ∨ x r ∈ A3 := fun r => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hL4'_hit A3 hA3 (Bs r) (hBs_mem r)]; decide)
    obtain ⟨hv3, hvB⟩ := mem_inter.mp hv
    rw [hBs_tri r] at hvB; simp only [mem_insert, mem_singleton] at hvB
    rcases hvB with rfl | rfl | rfl; exact Or.inl hv3; exact Or.inr (Or.inl hv3); exact Or.inr (Or.inr hv3)
  have hA3_a2_0 : a2 0 ∉ A3 := fun h => ha12 0 (hA3_uniq_r 0 (a1 0) (a2 0) (hBs_tri 0 ▸ by simp) (hBs_tri 0 ▸ by simp) hA3_a1_0 h)
  have hA3_x_0 : x 0 ∉ A3 := fun h => ha1x 0 (hA3_uniq_r 0 (a1 0) (x 0) (hBs_tri 0 ▸ by simp) (hBs_tri 0 ▸ by simp) hA3_a1_0 h)
  have hA3_v4 : v4 ∉ A3 := fun h => (mem_sdiff.mp hA3).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA3).1, h⟩)
  have hA3_im : A3.image φ = cA3 isCls2 := by
    cases hcls : isCls2
    · have hdj32 : Disjoint A3 A2 := hA3_cls3 hcls
      have hno_a2 : ∀ r : Fin 4, a2 r ∉ A3 := fun r h => Finset.disjoint_left.mp hdj32 h (ha2_A2 r)
      have hx_in : ∀ r : Fin 4, r ≠ 0 → x r ∈ A3 := fun r hr => by
        rcases hA3_hit_r r with h | h | h
        · exact absurd h (hA3_no_a1_pos r hr)
        · exact absurd h (hno_a2 r)
        · exact h
      refine himg_eq A3 (cA3 false) fun k => ?_
      fin_cases k <;> dsimp only [ψ]
      · simp [hA3_v4, cA3]
      · simp [hA3_a1_0, cA3]
      · simp [hA3_a2_0, cA3]
      · simp [hA3_x_0, cA3]
      · simp [hA3_no_a1_pos 1 (by decide), cA3]
      · simp [hno_a2 1, cA3]
      · simp [hx_in 1 (by decide), cA3]
      · simp [hA3_no_a1_pos 2 (by decide), cA3]
      · simp [hno_a2 2, cA3]
      · simp [hx_in 2 (by decide), cA3]
      · simp [hA3_no_a1_pos 3 (by decide), cA3]
      · simp [hno_a2 3, cA3]
      · simp [hx_in 3 (by decide), cA3]
    · obtain ⟨w1, hw1⟩ := hA3_cls2 hcls
      have hw1_3 : w1 ∈ A3 := (mem_inter.mp (mem_inter.mp hw1).1).1
      have hw1_2 : w1 ∈ A2 := (mem_inter.mp (mem_inter.mp hw1).1).2
      have hw1_B1 : w1 ∈ (Bs 1).erase v4 := mem_erase.mpr ⟨fun h => hA3_v4 (h ▸ hw1_3), (mem_inter.mp hw1).2⟩
      have hA3_a2_1 : a2 1 ∈ A3 := by
        have h1 := hL4'_hit A2 hA2 (Bs 1) (hBs_mem 1)
        have heq : w1 = a2 1 := by
          by_contra hne
          have h2 := (card_pair hne).symm.trans_le (card_le_card (insert_subset
            (mem_inter.mpr ⟨hw1_2, hw1_B1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2_A2 1, hBs_tri 1 ▸ by simp⟩))))
          omega
        exact heq ▸ hw1_3
      have hA3_x_1 : x 1 ∉ A3 := fun h => ha2x 1 (hA3_uniq_r 1 (a2 1) (x 1) (hBs_tri 1 ▸ by simp) (hBs_tri 1 ▸ by simp) hA3_a2_1 h)
      have hno_a2_23 : ∀ r : Fin 4, r ≠ 1 → a2 r ∉ A3 := fun r hr h => by
        have hne : a2 1 ≠ a2 r := fun heq => Finset.disjoint_left.mp (hBs_disj 1 r hr.symm)
          (show a2 1 ∈ (Bs 1).erase v4 by rw [hBs_tri 1]; simp) (heq ▸ (show a2 r ∈ (Bs r).erase v4 by rw [hBs_tri r]; simp))
        have h2 : 2 ≤ (A3 ∩ A2).card := (card_pair hne).symm.trans_le (card_le_card (insert_subset
          (mem_inter.mpr ⟨hA3_a2_1, ha2_A2 1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, ha2_A2 r⟩))))
        have := hlin A3 (mem_filter.mp (mem_sdiff.mp hA3).1).1 A2 (mem_filter.mp (mem_sdiff.mp hA2).1).1 hA23.symm
        omega
      have hx_in_23 : ∀ r : Fin 4, r ≠ 0 → r ≠ 1 → x r ∈ A3 := fun r h0 h1 => by
        rcases hA3_hit_r r with h | h | h
        · exact absurd h (hA3_no_a1_pos r h0)
        · exact absurd h (hno_a2_23 r h1)
        · exact h
      refine himg_eq A3 (cA3 true) fun k => ?_
      fin_cases k <;> dsimp only [ψ]
      · simp [hA3_v4, cA3]
      · simp [hA3_a1_0, cA3]
      · simp [hA3_a2_0, cA3]
      · simp [hA3_x_0, cA3]
      · simp [hA3_no_a1_pos 1 (by decide), cA3]
      · simp [hA3_a2_1, cA3]
      · simp [hA3_x_1, cA3]
      · simp [hA3_no_a1_pos 2 (by decide), cA3]
      · simp [hno_a2_23 2 (by decide), cA3]
      · simp [hx_in_23 2 (by decide) (by decide), cA3]
      · simp [hA3_no_a1_pos 3 (by decide), cA3]
      · simp [hno_a2_23 3 (by decide), cA3]
      · simp [hx_in_23 3 (by decide) (by decide), cA3]
  refine ⟨isCls2, φ, ?_⟩
  have hL4_part : mkL4 L = {Bs 0, Bs 1, Bs 2, Bs 3, A1, A2, A3} := by
    ext b; simp only [mem_insert, mem_singleton]
    constructor
    · intro hb
      by_cases hbB : b ∈ Bstar
      · obtain ⟨r, _, rfl⟩ := mem_image.mp (hBs_img.symm ▸ hbB)
        fin_cases r <;> simp
      · have hb' : b ∈ ({A1, A2, A3} : Finset Block13) := hL4'_A ▸ mem_sdiff.mpr ⟨hb, hbB⟩
        simp only [mem_insert, mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (mem_filter.mp (hBs_mem 0)).1
      · exact (mem_filter.mp (hBs_mem 1)).1
      · exact (mem_filter.mp (hBs_mem 2)).1
      · exact (mem_filter.mp (hBs_mem 3)).1
      · exact (mem_sdiff.mp hA1).1
      · exact (mem_sdiff.mp hA2).1
      · exact (mem_sdiff.mp hA3).1
  rw [hL4_part]
  simp only [image_insert, image_singleton, hBs_im 0, hBs_im 1, hBs_im 2, hBs_im 3, hA1_im, hA2_im, hA3_im]

end E19H44H2R1Leaf2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov _h10 h12 hb4 hn4 hno34 _hk7 hP_le2 hk4_1
  obtain ⟨isCls2, φ, hL4_im⟩ := E19H44H2R1Leaf2.exists_canon_iso L hsize hlin hcov hb4 hn4 hno34 hP_le2 hk4_1
  let L' : Finset (Finset (Fin 13)) := L.image (fun b => b.image φ)
  have himg_inj : Function.Injective (fun b : Finset (Fin 13) => b.image φ) :=
    fun a b h => by ext v; simpa [mem_image, φ.injective.eq_iff] using Finset.ext_iff.mp h (φ v)
  have hcard_im : ∀ b : Finset (Fin 13), (b.image φ).card = b.card :=
    fun b => card_image_of_injective b φ.injective
  have hinter_im : ∀ a b : Finset (Fin 13), (a.image φ) ∩ (b.image φ) = (a ∩ b).image φ :=
    fun a b => by
      ext v; simp only [mem_inter, mem_image]
      exact ⟨fun ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩⟩ => ⟨x, ⟨hx, φ.injective (hxv.trans hyv.symm) ▸ hy⟩, hxv⟩,
        fun ⟨x, ⟨hx, hy⟩, hxv⟩ => ⟨⟨x, hx, hxv⟩, ⟨x, hy, hxv⟩⟩⟩
  have hL4_eq : L'.filter (fun b => b.card = 4) =
      {E19H44H2R1Leaf2.cB 0, E19H44H2R1Leaf2.cB 1, E19H44H2R1Leaf2.cB 2, E19H44H2R1Leaf2.cB 3,
       E19H44H2R1Leaf2.cA1, E19H44H2R1Leaf2.cA2, E19H44H2R1Leaf2.cA3 isCls2} := by
    rw [← hL4_im]; ext b; simp only [L', mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h4⟩; exact ⟨a, ⟨ha, by rwa [hcard_im] at h4⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h4⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by rw [hcard_im]; exact h4⟩
  have hL3_eq : L'.filter (fun b => 3 ≤ b.card) = L3.image (fun b => b.image φ) := by
    ext b; simp only [L', L3, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h3⟩; exact ⟨a, ⟨ha, by rwa [hcard_im] at h3⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h3⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by rw [hcard_im]; exact h3⟩
  have hsize' : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨b, hb, rfl⟩ := mem_image.mp ha; rw [hcard_im]; exact hsize b hb
  have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hab
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha
    obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
    rw [hinter_im, hcard_im]
    exact hlin a0 ha0 b0 hb0 (fun h => hab (congrArg _ h))
  have hcov' : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L', i ∈ e ∧ j ∈ e := by
    intro i j hij
    obtain ⟨e, he, hi, hj⟩ := hcov (φ.symm i) (φ.symm j) (fun h => hij (φ.symm.injective h))
    exact ⟨e.image φ, mem_image_of_mem _ he,
      mem_image.mpr ⟨φ.symm i, hi, φ.apply_symm_apply i⟩,
      mem_image.mpr ⟨φ.symm j, hj, φ.apply_symm_apply j⟩⟩
  have hb4' : ∀ b ∈ L', b.card ≤ 4 := by
    intro b hb; obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb; rw [hcard_im]; exact hb4 b0 hb0
  have hL3_12' : (L'.filter fun b => 3 ≤ b.card).card ≤ 12 := by
    rw [hL3_eq, card_image_of_injective _ himg_inj]; exact h12
  obtain ⟨c3', hc3'⟩ := E19H44H2R1Leaf2.color7_of_canon_L4 isCls2 L' hsize' hlin' hcov' hb4' hL3_12' hL4_eq
  refine ⟨fun A => c3' ⟨A.1.image φ, by change A.1.image φ ∈ L'.filter fun b => 3 ≤ b.card; rw [hL3_eq]; exact mem_image_of_mem _ A.2⟩, fun A B hAB hne => ?_⟩
  refine hc3' _ _ (fun h => hAB (Subtype.ext (himg_inj (congrArg Subtype.val h)))) ?_
  obtain ⟨v, hv⟩ := hne
  exact ⟨φ v, mem_inter.mpr ⟨mem_image_of_mem φ (mem_inter.mp hv).1, mem_image_of_mem φ (mem_inter.mp hv).2⟩⟩

end
