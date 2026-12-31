import OMAReductions.R_Erdos128_erdos_128_R4_H2_R1
import Mathlib

/-!
# Odd-Cycle Packing & Odd-Girth `≥ 15` Exclusion for `R4.H2.R1.H2` (`χ ≥ 4`)
(Independent Lean 4 Verification & Full `SimpleGraph V` Lift of `astra-07` Passes 68 & 69)
-/

namespace H2OddCyclePackingExclusion

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Cyclic addition on `Fin l` without `NeZero` typeclass friction. -/
private def finAdd {l : ℕ} (a b : Fin l) : Fin l :=
  ⟨(a.val + b.val) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

lemma finAdd_val {l : ℕ} (a b : Fin l) : (finAdd a b).val = (a.val + b.val) % l := rfl

lemma finAdd_zero {l : ℕ} (a : Fin l) : finAdd a ⟨0, Nat.zero_lt_of_lt a.isLt⟩ = a := by
  ext; simp [finAdd, Nat.mod_eq_of_lt a.isLt]

lemma finAdd_step {l : ℕ} (k t : Fin l) :
    (⟨((finAdd k t).val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin l) =
      finAdd k ⟨(t.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by
  ext
  simp only [finAdd_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

lemma finAdd_left_cancel {l : ℕ} (a : Fin l) : Function.Injective (finAdd a) := by
  intro b c hbc
  have hv := congrArg Fin.val hbc
  simp only [finAdd_val] at hv
  have hb := b.isLt; have hc := c.isLt; have ha := a.isLt
  have hdiff : b.val = c.val := by
    by_cases h1 : a.val + b.val < l <;> by_cases h2 : a.val + c.val < l
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · have hb1 : (a.val + b.val) % l = a.val + b.val := Nat.mod_eq_of_lt h1
      have hc1 : (a.val + c.val) % l = a.val + c.val - l := by
        have hlt : a.val + c.val - l < l := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      omega
    · have hb1 : (a.val + b.val) % l = a.val + b.val - l := by
        have hlt : a.val + b.val - l < l := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      have hc1 : (a.val + c.val) % l = a.val + c.val := Nat.mod_eq_of_lt h2
      omega
    · have hb1 : (a.val + b.val) % l = a.val + b.val - l := by
        have hlt : a.val + b.val - l < l := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      have hc1 : (a.val + c.val) % l = a.val + c.val - l := by
        have hlt : a.val + c.val - l < l := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      omega
  exact Fin.ext hdiff

lemma finAdd_left_surj {l : ℕ} (a : Fin l) : Function.Surjective (finAdd a) := by
  intro y
  have ha := a.isLt; have hy := y.isLt
  refine ⟨⟨(l + y.val - a.val) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩, ?_⟩
  ext
  simp only [finAdd_val, Nat.add_mod_mod]
  by_cases hay : a.val ≤ y.val
  · have h1 : l + y.val - a.val = l + (y.val - a.val) := by omega
    rw [h1, show a.val + (l + (y.val - a.val)) = l + y.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hy]
  · have h1 : a.val + (l + y.val - a.val) = l + y.val := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hy]

/-- An injective odd cycle `c : Fin l → V` contained in `R : Finset V`. -/
private structure IsOddCycleIn {V : Type*} (G : SimpleGraph V) (R : Finset V) (l : ℕ) (c : Fin l → V) : Prop where
  odd_len : Odd l
  len_ge3 : 3 ≤ l
  inj : Function.Injective c
  mem_R : ∀ i : Fin l, c i ∈ R
  adj_next : ∀ i : Fin l, G.Adj (c i) (c ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩)

section OddCycleBFS

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isOddCycleIn_mono {R₁ R₂ : Finset V} (hsub : R₁ ⊆ R₂) {l : ℕ} {c : Fin l → V}
    (hc : IsOddCycleIn G R₁ l c) : IsOddCycleIn G R₂ l c :=
  ⟨hc.odd_len, hc.len_ge3, hc.inj, fun i => hsub (hc.mem_R i), hc.adj_next⟩

omit [Fintype V] in
/-- Triangle-free neighbor bound along any odd cycle `c`: at most `(l - 1) / 2` neighbors on `c`. -/
theorem indep_contacts_le_half_cycle (htf : G.CliqueFree 3) {R : Finset V} {l : ℕ} {c : Fin l → V}
    (hc : IsOddCycleIn G R l c) (y : V) :
    (Finset.univ.filter fun i : Fin l => G.Adj y (c i)).card ≤ (l - 1) / 2 := by
  have hl3 := hc.len_ge3
  let step : Fin l → Fin l := fun i => ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩
  have hstep_inj : Function.Injective step := by
    intro a b hab
    have h := congrArg Fin.val hab
    simp only [step] at h
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val + 1 < l <;> by_cases hb1 : b.val + 1 < l
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; exact Fin.ext (by omega)
    · have hb' : b.val + 1 = l := by omega
      rw [Nat.mod_eq_of_lt ha1, hb', Nat.mod_self] at h; exfalso; omega
    · have ha' : a.val + 1 = l := by omega
      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb1] at h; exfalso; omega
    · have ha' : a.val + 1 = l := by omega
      have hb' : b.val + 1 = l := by omega
      exact Fin.ext (by omega)
  let S := Finset.univ.filter fun i : Fin l => G.Adj y (c i)
  have hno_adj : ∀ i ∈ S, step i ∉ S := by
    intro i hi hi1
    have h1 : G.Adj y (c i) := (Finset.mem_filter.mp hi).2
    have h2 : G.Adj y (c (step i)) := (Finset.mem_filter.mp hi1).2
    have h3 : G.Adj (c i) (c (step i)) := hc.adj_next i
    refine htf {y, c i, c (step i)} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact absurd rfl hab | exact h1 | exact h2 | exact h3 |
        exact h1.symm | exact h2.symm | exact h3.symm
    · have ha : y ≠ c i := G.ne_of_adj h1
      have hb : y ≠ c (step i) := G.ne_of_adj h2
      have hc' : c i ≠ c (step i) := G.ne_of_adj h3
      rw [Finset.card_insert_of_notMem (by simp [ha, hb]), Finset.card_pair hc']
  let S' := S.image step
  have hdisj : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
    exact hno_adj i hi hx
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hstep_inj
  have hle_l : S.card + S'.card ≤ l := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin l)
  have hodd : l % 2 = 1 := Nat.odd_iff.mp hc.odd_len
  change S.card ≤ (l - 1) / 2
  omega

omit [Fintype V] in
/-- Shortest odd cycle in `R` satisfies the `2`-contact property for every `x ∈ R`. -/
theorem shortest_odd_cycle_two_contacts (htf : G.CliqueFree 3) {R : Finset V} {l : ℕ}
    {c : Fin l → V} (hc : IsOddCycleIn G R l c)
    (hmin : ∀ m : ℕ, ∀ c' : Fin m → V, IsOddCycleIn G R m c' → l ≤ m)
    {x : V} (hx : x ∈ R) :
    (Finset.univ.filter fun i : Fin l => G.Adj x (c i)).card ≤ 2 := by
  classical
  have hl3 : 3 ≤ l := hc.len_ge3
  let S := Finset.univ.filter fun i : Fin l => G.Adj x (c i)
  by_contra hgt
  change ¬ S.card ≤ 2 at hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let cr : Fin l → V := fun t => c (finAdd i₀ t)
  have hcr : IsOddCycleIn G R l cr := by
    refine ⟨hc.odd_len, hc.len_ge3, fun a b hab => finAdd_left_cancel i₀ (hc.inj hab),
      fun t => hc.mem_R _, fun t => ?_⟩
    simpa only [cr, finAdd_step] using hc.adj_next (finAdd i₀ t)
  let Sr := Finset.univ.filter fun t : Fin l => G.Adj x (cr t)
  let z0 : Fin l := ⟨0, by omega⟩
  have h0_mem : z0 ∈ Sr := by
    simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and, cr, z0, finAdd_zero]
    exact (Finset.mem_filter.mp hi₀).2
  have hSr_card : Sr.card = S.card := by
    refine Finset.card_bij (fun t _ => finAdd i₀ t) (fun t ht => ?_)
      (fun a _ b _ hab => finAdd_left_cancel i₀ hab) (fun i hi => ?_)
    · simpa [Sr, S, cr] using ht
    · obtain ⟨t, ht⟩ := finAdd_left_surj i₀ i
      refine ⟨t, ?_, ht⟩
      simpa [Sr, S, cr, ht] using hi
  by_cases hx_on : ∃ k : Fin l, cr k = x
  · obtain ⟨k, rfl⟩ := hx_on
    let c2 : Fin l → V := fun t => cr (finAdd k t)
    have hc2 : IsOddCycleIn G R l c2 := by
      refine ⟨hcr.odd_len, hcr.len_ge3, fun a b hab => finAdd_left_cancel k (hcr.inj hab),
        fun t => hcr.mem_R _, fun t => ?_⟩
      simpa only [c2, finAdd_step] using hcr.adj_next (finAdd k t)
    let S2 := Finset.univ.filter fun t : Fin l => G.Adj (c2 z0) (c2 t)
    have hS2_card : S2.card = S.card := by
      rw [← hSr_card]
      refine Finset.card_bij (fun t _ => finAdd k t) (fun t ht => ?_)
        (fun a _ b _ hab => finAdd_left_cancel k hab) (fun t ht => ?_)
      · simp only [S2, c2, z0, finAdd_zero, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht
      · obtain ⟨u, hu⟩ := finAdd_left_surj k t
        refine ⟨u, ?_, hu⟩
        simp only [S2, c2, z0, finAdd_zero, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rwa [hu]
    have hS2_3 : 3 ≤ S2.card := by omega
    let i1 : Fin l := ⟨1, by omega⟩
    let il1 : Fin l := ⟨l - 1, by omega⟩
    have hex : ∃ j : Fin l, j ∈ S2 ∧ j ≠ i1 ∧ j ≠ il1 := by
      by_contra hno
      push Not at hno
      have hsub : S2 ⊆ {i1, il1} := fun j hj => by
        by_cases h1 : j = i1
        · simp [h1]
        · simp [hno j hj h1]
      have h2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨j, hjS2, hj1, hj_neg1⟩ := hex
    have hadj0j : G.Adj (c2 z0) (c2 j) := (Finset.mem_filter.mp hjS2).2
    have hj0 : j ≠ z0 := by intro h0; rw [h0] at hadj0j; exact G.loopless.irrefl _ hadj0j
    have hj_lt : j.val < l := j.isLt
    have hj_val2 : 2 ≤ j.val ∧ j.val ≤ l - 2 := by
      have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have hjv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
      have hjvl : j.val ≠ l - 1 := fun h => hj_neg1 (Fin.ext h)
      omega
    have hj_val3 : 3 ≤ j.val ∧ j.val ≤ l - 3 := by
      have hne2 : j.val ≠ 2 := by
        intro h2
        have hj2 : j = ⟨2, by omega⟩ := Fin.ext h2
        rw [hj2] at hadj0j
        have h01 : G.Adj (c2 z0) (c2 i1) := by
          have := hc2.adj_next z0
          convert this using 2; ext; simp [z0, i1, Nat.mod_eq_of_lt (by omega : 1 < l)]
        have h12 : G.Adj (c2 i1) (c2 ⟨2, by omega⟩) := by
          have := hc2.adj_next i1
          convert this using 2; ext; simp [i1, Nat.mod_eq_of_lt (by omega : 2 < l)]
        refine htf {c2 z0, c2 i1, c2 ⟨2, by omega⟩} ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first | exact absurd rfl hab | exact h01 | exact hadj0j | exact h12 |
            exact h01.symm | exact hadj0j.symm | exact h12.symm
        · have e1 : c2 z0 ≠ c2 i1 := G.ne_of_adj h01
          have e2 : c2 z0 ≠ c2 ⟨2, by omega⟩ := G.ne_of_adj hadj0j
          have e3 : c2 i1 ≠ c2 ⟨2, by omega⟩ := G.ne_of_adj h12
          rw [Finset.card_insert_of_notMem (by simp [e1, e2]), Finset.card_pair e3]
      have hnel2 : j.val ≠ l - 2 := by
        intro hl2
        have hjm : j = ⟨l - 2, by omega⟩ := Fin.ext hl2
        rw [hjm] at hadj0j
        have hl1_0 : G.Adj (c2 il1) (c2 z0) := by
          have := hc2.adj_next il1
          convert this using 2; ext; simp only [il1, z0]; rw [show l - 1 + 1 = l by omega, Nat.mod_self]
        have hl2_1 : G.Adj (c2 ⟨l - 2, by omega⟩) (c2 il1) := by
          have := hc2.adj_next ⟨l - 2, by omega⟩
          convert this using 2; ext; simp only [il1]; rw [show l - 2 + 1 = l - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        refine htf {c2 z0, c2 ⟨l - 2, by omega⟩, c2 il1} ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first | exact absurd rfl hab | exact hadj0j | exact hl1_0.symm | exact hl2_1 |
            exact hadj0j.symm | exact hl1_0 | exact hl2_1.symm
        · have e1 : c2 z0 ≠ c2 ⟨l - 2, by omega⟩ := G.ne_of_adj hadj0j
          have e2 : c2 z0 ≠ c2 il1 := (G.ne_of_adj hl1_0).symm
          have e3 : c2 ⟨l - 2, by omega⟩ ≠ c2 il1 := G.ne_of_adj hl2_1
          rw [Finset.card_insert_of_notMem (by simp [e1, e2]), Finset.card_pair e3]
      omega
    have hsum_odd : Odd (j.val + 1) ∨ Odd (l - j.val + 1) := by
      have ho : Odd l := hc2.odd_len
      rcases Nat.even_or_odd (j.val + 1) with he | ho1
      · right; obtain ⟨k1, hk1⟩ := he; obtain ⟨k2, hk2⟩ := ho
        refine ⟨k2 - k1 + 1, ?_⟩; omega
      · exact Or.inl ho1
    rcases hsum_odd with hodd1 | hodd2
    · let m := j.val + 1
      let cyc : Fin m → V := fun t => c2 ⟨t.val, by have := t.isLt; omega⟩
      have hcyc : IsOddCycleIn G R m cyc := by
        refine ⟨hodd1, by omega, ?_, fun t => hc2.mem_R _, fun t => ?_⟩
        · intro a b hab
          have := hc2.inj hab
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
        · have htlt := t.isLt
          by_cases hlast : t.val = j.val
          · have hmod : (t.val + 1) % m = 0 := by simp [m, hlast]
            simp only [cyc, hmod]
            convert hadj0j.symm using 2
            · ext; exact hlast
          · have hlt : t.val + 1 < m := by omega
            have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt hlt
            simp only [cyc, hmod]
            have hadj := hc2.adj_next ⟨t.val, by omega⟩
            convert hadj using 2
            ext; simp [Nat.mod_eq_of_lt (by omega : t.val + 1 < l)]
      have hm_ge := hmin m cyc hcyc
      omega
    · let m := l - j.val + 1
      let cyc : Fin m → V := fun t => if h : t.val = l - j.val then c2 z0 else c2 ⟨j.val + t.val, by have := t.isLt; omega⟩
      have hcyc : IsOddCycleIn G R m cyc := by
        refine ⟨hodd2, by omega, ?_, fun t => by by_cases h : t.val = l - j.val <;> simp [cyc, h, hc2.mem_R], fun t => ?_⟩
        · intro a b hab
          have ha_lt := a.isLt; have hb_lt := b.isLt
          by_cases ha : a.val = l - j.val <;> by_cases hb : b.val = l - j.val
          · exact Fin.ext (ha.trans hb.symm)
          · simp only [cyc, dif_pos ha, dif_neg hb] at hab
            have := congrArg Fin.val (hc2.inj hab)
            simp [z0] at this; omega
          · simp only [cyc, dif_neg ha, dif_pos hb] at hab
            have := congrArg Fin.val (hc2.inj hab)
            simp [z0] at this; omega
          · simp only [cyc, dif_neg ha, dif_neg hb] at hab
            have := congrArg Fin.val (hc2.inj hab)
            simp at this; exact Fin.ext (by omega)
        · have ht_lt := t.isLt
          by_cases ha : t.val = l - j.val
          · have hmod : (t.val + 1) % m = 0 := by simp [m, ha]
            simp only [cyc, dif_pos ha, hmod, dif_neg (show (0 : ℕ) ≠ l - j.val by omega), add_zero]
            exact hadj0j
          · by_cases ha1 : t.val + 1 = l - j.val
            · have hmod : (t.val + 1) % m = l - j.val := by
                rw [Nat.mod_eq_of_lt (by omega)]; exact ha1
              simp only [cyc, dif_neg ha, hmod, dif_pos (rfl : l - j.val = l - j.val)]
              have hadj := hc2.adj_next ⟨l - 1, by omega⟩
              convert hadj using 2
              · ext; simp; omega
              · ext; simp only [z0]; rw [show l - 1 + 1 = l by omega, Nat.mod_self]
            · have hlt : t.val + 1 < m := by omega
              have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt hlt
              simp only [cyc, dif_neg ha, hmod, dif_neg ha1]
              have hadj := hc2.adj_next ⟨j.val + t.val, by omega⟩
              convert hadj using 2
              ext; simp [Nat.mod_eq_of_lt (by omega : j.val + t.val + 1 < l)]; omega
      have hm_ge := hmin m cyc hcyc
      omega
  · push Not at hx_on
    have hSr_er : 2 ≤ (Sr.erase z0).card := by rw [Finset.card_erase_of_mem h0_mem]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (Sr.erase z0).card)
    have hp0 : p ≠ z0 := (Finset.mem_erase.mp hp).1
    have hq0 : q ≠ z0 := (Finset.mem_erase.mp hq).1
    have hpS : p ∈ Sr := (Finset.mem_erase.mp hp).2
    have hqS : q ∈ Sr := (Finset.mem_erase.mp hq).2
    have hadj0 : G.Adj x (cr z0) := (Finset.mem_filter.mp h0_mem).2
    have hadjp : G.Adj x (cr p) := (Finset.mem_filter.mp hpS).2
    have hadjq : G.Adj x (cr q) := (Finset.mem_filter.mp hqS).2
    have hab_wlog : ∃ a b : Fin l, 0 < a.val ∧ a.val < b.val ∧ G.Adj x (cr a) ∧ G.Adj x (cr b) := by
      rcases lt_trichotomy p.val q.val with hlt | heq | hgt
      · exact ⟨p, q, Nat.pos_of_ne_zero (fun h => hp0 (Fin.ext h)), hlt, hadjp, hadjq⟩
      · exact False.elim (hpq (Fin.ext heq))
      · exact ⟨q, p, Nat.pos_of_ne_zero (fun h => hq0 (Fin.ext h)), hgt, hadjq, hadjp⟩
    obtain ⟨a, b, ha0, hab, hadja, hadjb⟩ := hab_wlog
    have ha_lt := a.isLt; have hb_lt := b.isLt
    have hno_step : ∀ u v : Fin l, G.Adj x (cr u) → G.Adj x (cr v) →
        v.val ≠ (u.val + 1) % l := by
      intro u v hxu hxv huv
      have hv_eq : v = ⟨(u.val + 1) % l, Nat.mod_lt _ (by omega)⟩ := Fin.ext huv
      rw [hv_eq] at hxv
      have huu1 := hcr.adj_next u
      refine htf {x, cr u, cr ⟨(u.val + 1) % l, Nat.mod_lt _ (by omega)⟩} ⟨?_, ?_⟩
      · intro r hr s hs hrs
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr hs
        rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
        all_goals first | exact absurd rfl hrs | exact hxu | exact hxv | exact huu1 |
          exact hxu.symm | exact hxv.symm | exact huu1.symm
      · have e1 : x ≠ cr u := G.ne_of_adj hxu
        have e2 : x ≠ cr ⟨(u.val + 1) % l, Nat.mod_lt _ (by omega)⟩ := G.ne_of_adj hxv
        have e3 : cr u ≠ cr ⟨(u.val + 1) % l, Nat.mod_lt _ (by omega)⟩ := G.ne_of_adj huu1
        rw [Finset.card_insert_of_notMem (by simp [e1, e2]), Finset.card_pair e3]
    have ha2 : 2 ≤ a.val := by
      by_contra hlt
      have ha1 : a.val = 1 := by omega
      have h1 : a.val = (z0.val + 1) % l := by
        simp only [z0, zero_add]; rw [Nat.mod_eq_of_lt (by omega : 1 < l)]; exact ha1
      exact hno_step z0 a hadj0 hadja h1
    have hba2 : 2 ≤ b.val - a.val := by
      by_contra hlt
      have hb1 : b.val = a.val + 1 := by omega
      have h1 : b.val = (a.val + 1) % l := by rw [Nat.mod_eq_of_lt (by omega)]; exact hb1
      exact hno_step a b hadja hadjb h1
    have hlb2 : 2 ≤ l - b.val := by
      by_contra hlt
      have hb1 : b.val + 1 = l := by omega
      have h1 : z0.val = (b.val + 1) % l := by simp [z0, hb1]
      exact hno_step b z0 hadjb hadj0 h1
    have hodd_arc : Odd a.val ∨ Odd (b.val - a.val) ∨ Odd (l - b.val) := by
      by_contra hno
      push Not at hno
      have he1 := Nat.not_odd_iff_even.mp hno.1
      have he2 := Nat.not_odd_iff_even.mp hno.2.1
      have he3 := Nat.not_odd_iff_even.mp hno.2.2
      have hle : Even l := by
        have hl : l = a.val + (b.val - a.val) + (l - b.val) := by omega
        rw [hl]
        exact (he1.add he2).add he3
      exact (Nat.not_even_iff_odd.mpr hcr.odd_len) hle
    have mk_arc : ∀ (s : Fin l) (d : ℕ) (_hd : Odd d) (_h2d : 2 ≤ d) (hdl : d ≤ l - 4),
        G.Adj x (cr s) → G.Adj x (cr (finAdd s ⟨d, by omega⟩)) → False := by
      intro s d hd h2d hdl hxs hxe
      let m := d + 2
      let cyc : Fin m → V := fun t => if h : t.val = d + 1 then x else cr (finAdd s ⟨t.val, by have := t.isLt; omega⟩)
      have hcyc : IsOddCycleIn G R m cyc := by
        refine ⟨by obtain ⟨k, hk⟩ := hd; exact ⟨k + 1, by omega⟩, by omega, ?_, ?_, ?_⟩
        · intro u v huv
          have hu_lt := u.isLt; have hv_lt := v.isLt
          by_cases hu : u.val = d + 1 <;> by_cases hv : v.val = d + 1
          · exact Fin.ext (hu.trans hv.symm)
          · simp only [cyc, dif_pos hu, dif_neg hv] at huv
            exact False.elim (hx_on _ huv.symm)
          · simp only [cyc, dif_neg hu, dif_pos hv] at huv
            exact False.elim (hx_on _ huv)
          · simp only [cyc, dif_neg hu, dif_neg hv] at huv
            have heq := finAdd_left_cancel s (hcr.inj huv)
            have heqv := congrArg Fin.val heq
            exact Fin.ext heqv
        · intro t
          by_cases ht : t.val = d + 1
          · simp [cyc, ht, hx]
          · simp [cyc, ht, hcr.mem_R]
        · intro t
          have ht_lt := t.isLt
          by_cases ht : t.val = d + 1
          · have hmod : (t.val + 1) % m = 0 := by simp [m, ht]
            simp only [cyc, dif_pos ht, hmod, dif_neg (show (0 : ℕ) ≠ d + 1 by omega)]
            convert hxs using 2; ext; simp [finAdd_val, Nat.mod_eq_of_lt s.isLt]
          · by_cases ht1 : t.val + 1 = d + 1
            · have htd : t.val = d := by omega
              have hmod : (t.val + 1) % m = d + 1 := by
                rw [Nat.mod_eq_of_lt (by omega)]; exact ht1
              simp only [cyc, dif_neg ht, hmod, dif_pos (rfl : d + 1 = d + 1)]
              have hfin : (⟨t.val, by omega⟩ : Fin l) = ⟨d, by omega⟩ := Fin.ext htd
              rw [hfin]
              exact hxe.symm
            · have hlt : t.val + 1 < m := by omega
              have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt hlt
              simp only [cyc, dif_neg ht, hmod, dif_neg ht1]
              have hadj := hcr.adj_next (finAdd s ⟨t.val, by omega⟩)
              convert hadj using 2
              rw [finAdd_step]
              congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : t.val + 1 < l)]
      have hm_ge := hmin m cyc hcyc
      omega
    rcases hodd_arc with ha_odd | hba_odd | hlb_odd
    · refine mk_arc z0 a.val ha_odd ha2 (by omega) hadj0 ?_
      convert hadja using 2; ext; simp [finAdd_val, z0, Nat.mod_eq_of_lt ha_lt]
    · refine mk_arc a (b.val - a.val) hba_odd hba2 (by omega) hadja ?_
      convert hadjb using 2; ext; simp only [finAdd_val]
      rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb_lt]
    · refine mk_arc b (l - b.val) hlb_odd hlb2 (by omega) hadjb ?_
      convert hadj0 using 2; ext; simp only [finAdd_val, z0]
      rw [show b.val + (l - b.val) = l by omega, Nat.mod_self]

private def stepBFS (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) : Finset V :=
  S ∪ R.filter (fun v => ∃ u ∈ S, G.Adj u v)

private def reachBFS (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (r : V) : ℕ → Finset V
  | 0 => {r}
  | n + 1 => stepBFS G R (reachBFS G R r n)

omit [Fintype V] in
/-- **BFS Existence of an Odd Cycle (`¬ (G.induce R).Colorable 2`):** -/
theorem exists_odd_cycle_of_not_colorable2 :
    ∀ k : ℕ, ∀ R : Finset V, R.card = k →
      ¬ (G.induce (R : Set V)).Colorable 2 →
      ∃ l : ℕ, ∃ c : Fin l → V, IsOddCycleIn G R l c := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R hRcard hnot2
    by_cases hemp : R = ∅
    · subst hemp
      exfalso; apply hnot2
      refine ⟨⟨fun v => absurd v.2 (by simp), fun {a} => absurd a.2 (by simp)⟩⟩
    obtain ⟨r, hrR⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    let stepR : Finset V → Finset V := stepBFS G R
    let reach : ℕ → Finset V := reachBFS G R r
    have hreach_sub : ∀ n : ℕ, reach n ⊆ R := by
      intro n
      induction n with
      | zero => exact Finset.singleton_subset_iff.mpr hrR
      | succ n ihn =>
        intro v hv
        change v ∈ reach n ∪ R.filter (fun w => ∃ u ∈ reach n, G.Adj u w) at hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact ihn hv1
        · exact (Finset.mem_filter.mp hv2).1
    have hreach_mono : ∀ n : ℕ, reach n ⊆ reach (n + 1) := fun n => by
      change reach n ⊆ reach n ∪ _
      exact Finset.subset_union_left
    have hreach_mono_le : ∀ {m n : ℕ}, m ≤ n → reach m ⊆ reach n := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans (hreach_mono _)
    have hstab : ∃ k₀ : ℕ, k₀ ≤ R.card ∧ reach (k₀ + 1) = reach k₀ := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ t : ℕ, t ≤ R.card → t + 1 ≤ (reach t).card := by
        intro t ht
        induction t with
        | zero => change 1 ≤ ({r} : Finset V).card; simp
        | succ t iht =>
          have hss : reach t ⊂ reach (t + 1) :=
            Finset.ssubset_iff_of_subset (hreach_mono t) |>.mpr
              (by
                have hne := hno t (by omega)
                by_contra hall
                apply hne
                ext v; exact ⟨fun hv => by
                  by_contra hnv
                  exact hall ⟨v, hv, hnv⟩, fun hv => hreach_mono t hv⟩)
          have hlt := Finset.card_lt_card hss
          have := iht (by omega)
          omega
      have hbig := hgrow R.card le_rfl
      have hle := Finset.card_le_card (hreach_sub R.card)
      omega
    obtain ⟨k₀, hk₀, hfix⟩ := hstab
    have hComp_fix : ∀ m : ℕ, k₀ ≤ m → reach m = reach k₀ := by
      intro m hm
      induction hm with
      | refl => rfl
      | step _ ih => change stepR (reach _) = _; rw [ih]; exact hfix
    let Comp : Finset V := reach R.card
    have hComp_eq : Comp = reach k₀ := hComp_fix R.card hk₀
    have hComp_sub : Comp ⊆ R := hreach_sub R.card
    have hr_Comp : r ∈ Comp := hreach_mono_le (Nat.zero_le R.card) (by simp [reach, reachBFS])
    have hComp_closed : ∀ u ∈ Comp, ∀ v ∈ R, G.Adj u v → v ∈ Comp := by
      intro u hu v hvR huv
      have hu' : u ∈ reach k₀ := hComp_eq ▸ hu
      have hv1 : v ∈ reach (k₀ + 1) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, u, hu', huv⟩)
      rw [hfix] at hv1
      exact hComp_eq ▸ hv1
    have hex_depth : ∀ x ∈ Comp, ∃ t : ℕ, x ∈ reach t := fun x hx => ⟨R.card, hx⟩
    let depth (x : V) : ℕ := if hx : x ∈ Comp then Nat.find (hex_depth x hx) else 0
    have hdepth_mem : ∀ {x : V}, x ∈ Comp → x ∈ reach (depth x) := fun {x} hx => by
      simp only [depth, dif_pos hx]
      exact Nat.find_spec (hex_depth x hx)
    have hdepth_min : ∀ {x : V} {t : ℕ}, x ∈ Comp → x ∈ reach t → depth x ≤ t := fun {x t} hx ht => by
      simp only [depth, dif_pos hx]
      exact Nat.find_min' (hex_depth x hx) ht
    have hdepth_zero : ∀ {x : V}, x ∈ Comp → (depth x = 0 ↔ x = r) := fun {x} hx => by
      constructor
      · intro hd0
        have hm := hdepth_mem hx
        rw [hd0] at hm
        simpa [reach, reachBFS] using hm
      · rintro rfl
        exact Nat.eq_zero_of_le_zero (hdepth_min hx (by simp [reach, reachBFS]))
    have hdepth_adj : ∀ {u v : V}, u ∈ Comp → v ∈ Comp → G.Adj u v →
        depth v ≤ depth u + 1 := fun {u v} hu hv huv => by
      have hm := hdepth_mem hu
      have hv1 : v ∈ reach (depth u + 1) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hComp_sub hv, u, hm, huv⟩)
      exact hdepth_min hv hv1
    by_cases hsame : ∃ u ∈ Comp, ∃ v ∈ Comp, G.Adj u v ∧ depth u = depth v
    · obtain ⟨u, hu, v, hv, huv, hdeq⟩ := hsame
      let d := depth u
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have h0 : depth u = 0 := by omega
        have hur : u = r := (hdepth_zero hu).mp h0
        have hvr : v = r := (hdepth_zero hv).mp (hdeq ▸ h0)
        rw [hur, hvr] at huv
        exact G.loopless.irrefl r huv
      have hparent_ex : ∀ x : V, x ∈ Comp → 1 ≤ depth x →
          ∃ p ∈ Comp, G.Adj p x ∧ depth p = depth x - 1 := by
        intro x hx hdx
        have hm := hdepth_mem hx
        have hne0 : depth x ≠ 0 := by omega
        obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        rw [hk1] at hm
        rcases Finset.mem_union.mp hm with hm_prev | hm_step
        · have := hdepth_min hx hm_prev; omega
        · obtain ⟨_, p, hp, hpx⟩ := Finset.mem_filter.mp hm_step
          have hx_k0 : x ∈ reach k₀ := hComp_eq ▸ hx
          have hdk0 : depth x ≤ k₀ := hdepth_min hx hx_k0
          have hk1_R : k1 ≤ R.card := by omega
          have hpC : p ∈ Comp := hreach_mono_le hk1_R hp
          have hdp1 : depth p ≤ k1 := hdepth_min hpC hp
          have hdp2 : depth x ≤ depth p + 1 := hdepth_adj hpC hx hpx
          refine ⟨p, hpC, hpx, by omega⟩
      let parent (x : V) : V :=
        if hx : x ∈ Comp ∧ 1 ≤ depth x then Classical.choose (hparent_ex x hx.1 hx.2) else r
      have hpar_spec : ∀ x : V, x ∈ Comp → 1 ≤ depth x →
          parent x ∈ Comp ∧ G.Adj (parent x) x ∧ depth (parent x) = depth x - 1 := by
        intro x hx hdx
        simp only [parent, dif_pos (And.intro hx hdx)]
        exact Classical.choose_spec (hparent_ex x hx hdx)
      let uSeq : ℕ → V := fun t => parent^[t] u
      let vSeq : ℕ → V := fun t => parent^[t] v
      have hu_prop : ∀ t : ℕ, t ≤ d →
          uSeq t ∈ Comp ∧ depth (uSeq t) = d - t ∧ (t < d → G.Adj (uSeq (t + 1)) (uSeq t)) := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨hu, by simp [uSeq, d], fun h0d => ?_⟩
          have h1 : 1 ≤ depth (uSeq 0) := by simp only [uSeq, Function.iterate_zero, id_eq]; exact hd_pos
          exact (hpar_spec (uSeq 0) hu h1).2.1
        | succ t iht =>
          obtain ⟨htC, htd, _⟩ := iht (by omega)
          have h1 : 1 ≤ depth (uSeq t) := by rw [htd]; omega
          have hp_s := hpar_spec (uSeq t) htC h1
          have hsu : uSeq (t + 1) = parent (uSeq t) := Function.iterate_succ_apply' parent t u
          rw [hsu]
          refine ⟨hp_s.1, by rw [hp_s.2.2, htd]; omega, fun hlt => ?_⟩
          have h1' : 1 ≤ depth (parent (uSeq t)) := by rw [hp_s.2.2, htd]; omega
          have hsu2 : uSeq (t + 2) = parent (parent (uSeq t)) := by
            dsimp only [uSeq]; rw [Function.iterate_succ_apply', ← show uSeq (t + 1) = parent (uSeq t) from hsu]
          rw [hsu2]
          exact (hpar_spec _ hp_s.1 h1').2.1
      have hv_prop : ∀ t : ℕ, t ≤ d →
          vSeq t ∈ Comp ∧ depth (vSeq t) = d - t ∧ (t < d → G.Adj (vSeq (t + 1)) (vSeq t)) := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨hv, by simp [vSeq, d, hdeq], fun h0d => ?_⟩
          have h1 : 1 ≤ depth (vSeq 0) := by simp only [vSeq, Function.iterate_zero, id_eq, ← hdeq]; exact hd_pos
          exact (hpar_spec (vSeq 0) hv h1).2.1
        | succ t iht =>
          obtain ⟨htC, htd, _⟩ := iht (by omega)
          have h1 : 1 ≤ depth (vSeq t) := by rw [htd]; omega
          have hp_s := hpar_spec (vSeq t) htC h1
          have hsv : vSeq (t + 1) = parent (vSeq t) := Function.iterate_succ_apply' parent t v
          rw [hsv]
          refine ⟨hp_s.1, by rw [hp_s.2.2, htd]; omega, fun hlt => ?_⟩
          have h1' : 1 ≤ depth (parent (vSeq t)) := by rw [hp_s.2.2, htd]; omega
          have hsv2 : vSeq (t + 2) = parent (parent (vSeq t)) := by
            dsimp only [vSeq]; rw [Function.iterate_succ_apply', ← show vSeq (t + 1) = parent (vSeq t) from hsv]
          rw [hsv2]
          exact (hpar_spec _ hp_s.1 h1').2.1
      have hud_r : uSeq d = r := (hdepth_zero (hu_prop d le_rfl).1).mp (by rw [(hu_prop d le_rfl).2.1]; simp)
      have hvd_r : vSeq d = r := (hdepth_zero (hv_prop d le_rfl).1).mp (by rw [(hv_prop d le_rfl).2.1]; simp)
      have hex_meet : ∃ t : ℕ, 1 ≤ t ∧ uSeq t = vSeq t := ⟨d, hd_pos, hud_r.trans hvd_r.symm⟩
      let m := Nat.find hex_meet
      have hm_spec : 1 ≤ m ∧ uSeq m = vSeq m := Nat.find_spec hex_meet
      have hm_le : m ≤ d := Nat.find_min' hex_meet ⟨hd_pos, hud_r.trans hvd_r.symm⟩
      have hm_min : ∀ k : ℕ, 1 ≤ k → k < m → uSeq k ≠ vSeq k := fun k hk1 hkm heq =>
        Nat.find_min hex_meet hkm ⟨hk1, heq⟩
      let l := 2 * m + 1
      let cyc : Fin l → V := fun i => if h : i.val ≤ m then uSeq i.val else vSeq (2 * m - i.val)
      refine ⟨l, cyc, ⟨m, rfl⟩, by omega, ?_, ?_, ?_⟩
      · intro a b hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        by_cases ha : a.val ≤ m <;> by_cases hb : b.val ≤ m
        · simp only [cyc, dif_pos ha, dif_pos hb] at hab
          have hda := (hu_prop a.val (by omega)).2.1
          have hdb := (hu_prop b.val (by omega)).2.1
          have : depth (uSeq a.val) = depth (uSeq b.val) := congrArg depth hab
          rw [hda, hdb] at this
          exact Fin.ext (by omega)
        · simp only [cyc, dif_pos ha, dif_neg hb] at hab
          have hda := (hu_prop a.val (by omega)).2.1
          have hdb := (hv_prop (2 * m - b.val) (by omega)).2.1
          have hdeq' : depth (uSeq a.val) = depth (vSeq (2 * m - b.val)) := congrArg depth hab
          rw [hda, hdb] at hdeq'
          have hidx : a.val = 2 * m - b.val := by omega
          by_cases ha0 : a.val = 0
          · have hb2m : 2 * m - b.val = 0 := by omega
            have huv0 : uSeq 0 = vSeq 0 := by simpa [ha0, hb2m] using hab
            exact False.elim (G.ne_of_adj huv (by simpa [uSeq, vSeq] using huv0))
          · have h1a : 1 ≤ a.val := by omega
            have ham : a.val < m := by omega
            exact False.elim (hm_min a.val h1a ham (by rw [← hidx] at hab; exact hab))
        · simp only [cyc, dif_neg ha, dif_pos hb] at hab
          have hda := (hv_prop (2 * m - a.val) (by omega)).2.1
          have hdb := (hu_prop b.val (by omega)).2.1
          have hdeq' : depth (vSeq (2 * m - a.val)) = depth (uSeq b.val) := congrArg depth hab
          rw [hda, hdb] at hdeq'
          have hidx : b.val = 2 * m - a.val := by omega
          by_cases hb0 : b.val = 0
          · have ha2m : 2 * m - a.val = 0 := by omega
            have huv0 : vSeq 0 = uSeq 0 := by simpa [hb0, ha2m] using hab
            exact False.elim (G.ne_of_adj huv (by simpa [uSeq, vSeq] using huv0.symm))
          · have h1b : 1 ≤ b.val := by omega
            have hbm : b.val < m := by omega
            exact False.elim (hm_min b.val h1b hbm (by rw [← hidx] at hab; exact hab.symm))
        · simp only [cyc, dif_neg ha, dif_neg hb] at hab
          have hda := (hv_prop (2 * m - a.val) (by omega)).2.1
          have hdb := (hv_prop (2 * m - b.val) (by omega)).2.1
          have : depth (vSeq (2 * m - a.val)) = depth (vSeq (2 * m - b.val)) := congrArg depth hab
          rw [hda, hdb] at this
          exact Fin.ext (by omega)
      · intro i
        have hi_lt := i.isLt
        by_cases hi : i.val ≤ m
        · simp only [cyc, dif_pos hi]
          exact hComp_sub (hu_prop i.val (by omega)).1
        · simp only [cyc, dif_neg hi]
          exact hComp_sub (hv_prop (2 * m - i.val) (by omega)).1
      · intro i
        have hi_lt := i.isLt
        by_cases hi_lt_m : i.val < m
        · have hmod : (i.val + 1) % l = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [cyc, dif_pos (by omega : i.val ≤ m), hmod, dif_pos (by omega : i.val + 1 ≤ m)]
          exact (hu_prop i.val (by omega)).2.2 (by omega) |>.symm
        · by_cases him : i.val = m
          · have hmod : (i.val + 1) % l = m + 1 := by rw [him, Nat.mod_eq_of_lt (by omega)]
            have h1 : cyc i = uSeq m := by simp only [cyc, dif_pos (by omega : i.val ≤ m), him]
            have h2 : cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ = vSeq (m - 1) := by
              simp only [cyc, hmod, dif_neg (by omega : ¬ m + 1 ≤ m),
                show 2 * m - (m + 1) = m - 1 by omega]
            rw [h1, h2, hm_spec.2]
            have hm1_lt : m - 1 < d := by have := hm_le; omega
            have hadj := (hv_prop (m - 1) (by omega)).2.2 hm1_lt
            rwa [show (m - 1) + 1 = m by omega] at hadj
          · by_cases hil : i.val + 1 = l
            · have hi2m : i.val = 2 * m := by omega
              have hmod : (i.val + 1) % l = 0 := by rw [hil, Nat.mod_self]
              have h1 : cyc i = vSeq 0 := by
                simp only [cyc, dif_neg (by omega : ¬ i.val ≤ m), hi2m, Nat.sub_self]
              have h2 : cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ = uSeq 0 := by
                simp only [cyc, hmod, dif_pos (Nat.zero_le m)]
              rw [h1, h2]
              simpa [uSeq, vSeq] using huv.symm
            · have hlt : i.val + 1 < l := by omega
              have hmod : (i.val + 1) % l = i.val + 1 := Nat.mod_eq_of_lt hlt
              simp only [cyc, dif_neg (by omega : ¬ i.val ≤ m), hmod, dif_neg (by omega : ¬ i.val + 1 ≤ m)]
              have hadj := (hv_prop (2 * m - (i.val + 1)) (by omega)).2.2 (by omega)
              convert hadj using 1
              · congr 1; omega
    · -- No edge inside `Comp` has equal depth, so `Comp` is 2-colorable!
      push Not at hsame
      have hComp_2col : (G.induce (Comp : Set V)).Colorable 2 := by
        refine ⟨⟨fun u => ⟨depth u.1 % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
        intro ⟨u, hu⟩ ⟨v, hv⟩ huv hne
        have huv' : G.Adj u v := huv
        have h1 : depth v ≤ depth u + 1 := hdepth_adj hu hv huv'
        have h2 : depth u ≤ depth v + 1 := hdepth_adj hv hu huv'.symm
        have hne_d : depth u ≠ depth v := hsame u hu v hv huv'
        have hmod : depth u % 2 ≠ depth v % 2 := by omega
        exact hmod (congrArg Fin.val hne)
      -- Since `Comp` is 2-colorable and disconnected from `R \ Comp`, `R \ Comp` cannot be 2-colorable!
      have hRest_not2 : ¬ (G.induce ((R \ Comp : Finset V) : Set V)).Colorable 2 := by
        intro ⟨col2⟩
        obtain ⟨col1⟩ := hComp_2col
        apply hnot2
        refine ⟨⟨fun v => if hv : v.1 ∈ Comp then col1 ⟨v.1, hv⟩ else col2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩, ?_⟩⟩
        intro ⟨u, huR⟩ ⟨v, hvR⟩ huv
        by_cases huC : u ∈ Comp <;> by_cases hvC : v ∈ Comp
        · simpa only [dif_pos huC, dif_pos hvC, completeGraph_eq_top, top_adj] using
            col1.valid (v := ⟨u, huC⟩) (w := ⟨v, hvC⟩) (show (G.induce (Comp : Set V)).Adj ⟨u, huC⟩ ⟨v, hvC⟩ from huv)
        · exact False.elim (hvC (hComp_closed u huC v hvR huv))
        · exact False.elim (huC (hComp_closed v hvC u huR huv.symm))
        · simpa only [dif_neg huC, dif_neg hvC, completeGraph_eq_top, top_adj] using
            col2.valid (v := ⟨u, Finset.mem_sdiff.mpr ⟨huR, huC⟩⟩)
              (w := ⟨v, Finset.mem_sdiff.mpr ⟨hvR, hvC⟩⟩)
              (show (G.induce ((R \ Comp : Finset V) : Set V)).Adj ⟨u, Finset.mem_sdiff.mpr ⟨huR, huC⟩⟩ ⟨v, Finset.mem_sdiff.mpr ⟨hvR, hvC⟩⟩ from huv)
      have hlt_card : (R \ Comp).card < k := by
        have hss : R \ Comp ⊂ R := Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
          ⟨r, hrR, fun h => (Finset.mem_sdiff.mp h).2 hr_Comp⟩
        rw [← hRcard]
        exact Finset.card_lt_card hss
      obtain ⟨l, c, hc⟩ := ih _ hlt_card (R \ Comp) rfl hRest_not2
      exact ⟨l, c, isOddCycleIn_mono G Finset.sdiff_subset hc⟩

omit [Fintype V] in
/-- Every non-2-colorable `R` contains a shortest odd cycle with `2`-contact bound inside `R`. -/
theorem exists_shortest_odd_cycle_of_not_colorable2 (htf : G.CliqueFree 3) (R : Finset V)
    (hnot2 : ¬ (G.induce (R : Set V)).Colorable 2) :
    ∃ l : ℕ, ∃ c : Fin l → V, IsOddCycleIn G R l c ∧
      (∀ m : ℕ, ∀ c' : Fin m → V, IsOddCycleIn G R m c' → l ≤ m) ∧
      (∀ x ∈ R, (Finset.univ.filter fun i : Fin l => G.Adj x (c i)).card ≤ 2) := by
  have hex : ∃ l : ℕ, ∃ c : Fin l → V, IsOddCycleIn G R l c :=
    exists_odd_cycle_of_not_colorable2 G R.card R rfl hnot2
  let l := Nat.find hex
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, ∀ c' : Fin m → V, IsOddCycleIn G R m c' → l ≤ m :=
    fun m c' hc' => Nat.find_min' hex ⟨c', hc'⟩
  exact ⟨l, c, hc, hmin, fun x hx => shortest_odd_cycle_two_contacts G htf hc hmin hx⟩

end OddCycleBFS

section CyclePackingAndExclusion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma isIndepSet_neighborFinset (htf : G.CliqueFree 3) (v : V) :
    G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  have hva : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp (Finset.mem_coe.mp ha)
  have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp (Finset.mem_coe.mp hb)
  refine htf {v, a, b} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | exact hva | exact hvb | exact hadj |
      exact hva.symm | exact hvb.symm | exact hadj.symm
  · have e1 : v ≠ a := G.ne_of_adj hva
    have e2 : v ≠ b := G.ne_of_adj hvb
    rw [Finset.card_insert_of_notMem (by simp [e1, e2]), Finset.card_pair hab]

/-- If `G` is triangle-free and not `3`-colorable, then `univ \ N(v)` is not `2`-colorable. -/
theorem not_colorable2_sdiff_neighborFinset (htf : G.CliqueFree 3) (hnot3 : ¬ G.Colorable 3)
    (v : V) :
    ¬ (G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).Colorable 2 := by
  intro ⟨col2⟩
  apply hnot3
  have hind := isIndepSet_neighborFinset G htf v
  refine ⟨⟨fun u => if hu : u ∈ G.neighborFinset v then ⟨2, by decide⟩
    else ⟨(col2 ⟨u, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)⟩).val,
      by omega⟩, ?_⟩⟩
  intro a b hab
  by_cases ha : a ∈ G.neighborFinset v <;> by_cases hb : b ∈ G.neighborFinset v
  · exact False.elim (hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (G.ne_of_adj hab) hab)
  · simp only [dif_pos ha, dif_neg hb]
    change (⟨2, by decide⟩ : Fin 3) ≠
      ⟨(col2 ⟨b, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)⟩).val, _⟩
    intro heq
    have h2 := congrArg Fin.val heq
    dsimp only at h2
    have hlt := (col2 ⟨b, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)⟩).isLt
    omega
  · simp only [dif_neg ha, dif_pos hb]
    change (⟨(col2 ⟨a, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)⟩).val, _⟩ : Fin 3) ≠
      ⟨2, by decide⟩
    intro heq
    have h2 := congrArg Fin.val heq
    dsimp only at h2
    have hlt := (col2 ⟨a, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)⟩).isLt
    omega
  · simp only [dif_neg ha, dif_neg hb]
    have hvalid := col2.valid (v := ⟨a, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)⟩)
      (w := ⟨b, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)⟩)
      (show (G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).Adj _ _ from hab)
    change (⟨(col2 _).val, _⟩ : Fin 3) ≠ ⟨(col2 _).val, _⟩
    intro heq
    have h2 := congrArg Fin.val heq
    dsimp only at h2
    exact hvalid (Fin.ext h2)

private noncomputable def crossEdges (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (B.filter (G.Adj u)).card

private noncomputable def inducedEdges2 (S : Finset V) : ℕ :=
  ∑ u ∈ S, (S.filter (G.Adj u)).card

omit [Fintype V] [DecidableEq V] in
lemma inducedEdges2_eq_twice_ncard (S : Finset V) :
    inducedEdges2 G S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges, inducedEdges2]
  rw [← Finset.sum_coe_sort S (fun u => (S.filter (G.Adj u)).card)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩)
    (fun v hv => ?_) (fun a _ b _ h => congrArg Subtype.val h) (fun w hw => ?_)
  · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
    exact (Finset.mem_filter.mp hv).2
  · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
    exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma inducedEdges2_eq_zero_of_isIndepSet {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    inducedEdges2 G S = 0 := by
  refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  intro v hv hadj
  exact hS hu hv (G.ne_of_adj hadj) hadj

omit [Fintype V] [DecidableEq V] in
lemma crossEdges_comm (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges]
  have h1 : ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 :=
    Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
  have h2 : ∑ v ∈ B, (A.filter (G.Adj v)).card = ∑ v ∈ B, ∑ u ∈ A, if G.Adj v u then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
    simp only [G.adj_comm]

omit [Fintype V] in
lemma crossEdges_union_left {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

omit [Fintype V] in
lemma crossEdges_union_right {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm G B A, crossEdges_comm G C A]

omit [Fintype V] in
lemma inducedEdges2_union {A B : Finset V} (hAB : Disjoint A B) :
    inducedEdges2 G (A ∪ B) = inducedEdges2 G A + 2 * crossEdges G A B + inducedEdges2 G B := by
  have hdisj : ∀ u : V, Disjoint (A.filter (G.Adj u)) (B.filter (G.Adj u)) := fun u =>
    hAB.mono (fun _ hx => (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).1)
  have hfilt : ∀ u : V, ((A ∪ B).filter (G.Adj u)).card =
      (A.filter (G.Adj u)).card + (B.filter (G.Adj u)).card := fun u => by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj u)]
  simp only [inducedEdges2, Finset.sum_union hAB, hfilt, Finset.sum_add_distrib]
  have hAB' : crossEdges G A B = ∑ u ∈ A, (B.filter (G.Adj u)).card := rfl
  have hBA' : crossEdges G B A = ∑ u ∈ B, (A.filter (G.Adj u)).card := rfl
  rw [← hAB', ← hBA', crossEdges_comm G B A]
  omega

omit [Fintype V] in
lemma inducedEdges2_union3 {P A B : Finset V} (hPA : Disjoint P A) (hPB : Disjoint P B)
    (hAB : Disjoint A B) :
    inducedEdges2 G (P ∪ A ∪ B) =
      inducedEdges2 G P + inducedEdges2 G A + inducedEdges2 G B +
        2 * crossEdges G P A + 2 * crossEdges G P B + 2 * crossEdges G A B := by
  rw [inducedEdges2_union G (Finset.disjoint_union_left.mpr ⟨hPB, hAB⟩)]
  rw [inducedEdges2_union G hPA, crossEdges_union_left G hPA]
  omega

lemma crossEdges_partition_sdiff (I P A B : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hAB : Disjoint A B)
    (hPAB : P ∪ A ∪ B = Finset.univ \ I) :
    crossEdges G I P + crossEdges G I A + crossEdges G I B =
      ∑ y ∈ I, (G.neighborFinset y).card := by
  have hX : crossEdges G I (Finset.univ \ I) = crossEdges G I P + crossEdges G I A + crossEdges G I B := by
    rw [← hPAB, crossEdges_union_right G (Finset.disjoint_union_left.mpr ⟨hPB, hAB⟩),
      crossEdges_union_right G hPA]
  rw [← hX]
  simp only [crossEdges]
  refine Finset.sum_congr rfl fun y hy => ?_
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun ⟨_, hz⟩ => hz
  · intro hyz
    exact ⟨fun hzI => hI hy hzI (G.ne_of_adj hyz) hyz, hyz⟩

omit [Fintype V] in
/-- **Cycle-Packing Decomposition:**
Given any `R : Finset V` with odd girth at least `L ≥ 3`, iteratively peeling shortest odd cycles
yields disjoint `P, A, B` partitioning `R` such that `A, B` are independent,
`L * inducedEdges2 G P ≤ 2 * P.card ^ 2`, `L * crossEdges G P A ≤ 2 * P.card * A.card`,
`L * crossEdges G P B ≤ 2 * P.card * B.card`, and every `y : V` sees `2 * d_P(y) ≤ P.card`. -/
theorem cycle_packing_decomposition (htf : G.CliqueFree 3) (L : ℕ) (hL3 : 3 ≤ L) :
    ∀ k : ℕ, ∀ R : Finset V, R.card = k →
      (∀ m : ℕ, ∀ c : Fin m → V, IsOddCycleIn G R m c → L ≤ m) →
      ∃ P A B : Finset V,
        Disjoint P A ∧ Disjoint P B ∧ Disjoint A B ∧ P ∪ A ∪ B = R ∧
        G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
        L * inducedEdges2 G P ≤ 2 * P.card ^ 2 ∧
        L * crossEdges G P A ≤ 2 * P.card * A.card ∧
        L * crossEdges G P B ≤ 2 * P.card * B.card ∧
        (∀ y : V, 2 * (P.filter (G.Adj y)).card ≤ P.card) ∧
        (P = ∅ → (G.induce (R : Set V)).Colorable 2) ∧
        (P.Nonempty → L ≤ P.card) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R hRcard hgirth
    by_cases hcol : (G.induce (R : Set V)).Colorable 2
    · obtain ⟨col2⟩ := hcol
      let A := R.filter fun u => ∃ hu : u ∈ R, col2 ⟨u, hu⟩ = 0
      let B := R \ A
      refine ⟨∅, A, B, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
        disjoint_sdiff_self_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.empty_union, Finset.union_sdiff_of_subset (fun _ hx => (Finset.mem_filter.mp hx).1)]
      · intro a ha b hb _ hadj
        obtain ⟨haR, _, hca0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        obtain ⟨hbR, _, hcb0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have hvalid := col2.valid (v := ⟨a, haR⟩) (w := ⟨b, hbR⟩)
          (show (G.induce (R : Set V)).Adj _ _ from hadj)
        change col2 ⟨a, haR⟩ ≠ col2 ⟨b, hbR⟩ at hvalid
        exact hvalid (hca0.trans hcb0.symm)
      · intro a ha b hb _ hadj
        obtain ⟨haR, hna⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
        obtain ⟨hbR, hnb⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)
        have ha1 : col2 ⟨a, haR⟩ = 1 := by
          have h0 : col2 ⟨a, haR⟩ ≠ 0 := fun h => hna (Finset.mem_filter.mpr ⟨haR, haR, h⟩)
          have hlt := (col2 ⟨a, haR⟩).isLt
          exact Fin.ext (by omega)
        have hb1 : col2 ⟨b, hbR⟩ = 1 := by
          have h0 : col2 ⟨b, hbR⟩ ≠ 0 := fun h => hnb (Finset.mem_filter.mpr ⟨hbR, hbR, h⟩)
          have hlt := (col2 ⟨b, hbR⟩).isLt
          exact Fin.ext (by omega)
        have hvalid := col2.valid (v := ⟨a, haR⟩) (w := ⟨b, hbR⟩)
          (show (G.induce (R : Set V)).Adj _ _ from hadj)
        change col2 ⟨a, haR⟩ ≠ col2 ⟨b, hbR⟩ at hvalid
        exact hvalid (ha1.trans hb1.symm)
      · simp [inducedEdges2]
      · simp [crossEdges]
      · simp [crossEdges]
      · intro y; simp
      · intro _; exact ⟨col2⟩
      · intro hne; exact absurd hne Finset.not_nonempty_empty
    · obtain ⟨l, c, hc, _, h2c⟩ := exists_shortest_odd_cycle_of_not_colorable2 G htf R hcol
      have hLl : L ≤ l := hgirth l c hc
      let Cset : Finset V := Finset.univ.image c
      have hC_sub : Cset ⊆ R := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact hc.mem_R i
      have hC_card : Cset.card = l :=
        (Finset.card_image_of_injective Finset.univ hc.inj).trans (Fintype.card_fin l)
      let R' := R \ Cset
      have hR'_lt : R'.card < k := by
        rw [← hRcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr ?_)
        have hpos : 0 < l := by omega
        obtain ⟨i0⟩ := Fin.pos_iff_nonempty.mp hpos
        exact ⟨c i0, hc.mem_R i0, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem c (Finset.mem_univ i0))⟩
      have hgirth' : ∀ m : ℕ, ∀ c' : Fin m → V, IsOddCycleIn G R' m c' → L ≤ m :=
        fun m c' hc' => hgirth m c' (isOddCycleIn_mono G Finset.sdiff_subset hc')
      obtain ⟨P', A, B, hP'A, hP'B, hAB, hR'eq, hAind, hBind, hPP', hP'A_e, hP'B_e, hhalf', _, _⟩ :=
        ih R'.card hR'_lt R' rfl hgirth'
      have hdisj_CR' : Disjoint Cset R' := disjoint_sdiff_self_right
      have hCA : Disjoint Cset A :=
        hdisj_CR'.mono_right (by rw [← hR'eq]; exact Finset.subset_union_right.trans Finset.subset_union_left)
      have hCB : Disjoint Cset B :=
        hdisj_CR'.mono_right (by rw [← hR'eq]; exact Finset.subset_union_right)
      have hCP' : Disjoint Cset P' :=
        hdisj_CR'.mono_right (by rw [← hR'eq]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      let P := Cset ∪ P'
      have hP_card : P.card = l + P'.card := by
        rw [Finset.card_union_of_disjoint hCP', hC_card]
      have hC_contact : ∀ x : V, (Cset.filter (G.Adj x)).card =
          (Finset.univ.filter fun i : Fin l => G.Adj x (c i)).card := by
        intro x
        have himg : (Finset.univ.filter fun i : Fin l => G.Adj x (c i)).image c =
            Cset.filter (G.Adj x) := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Cset]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
          · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hc.inj]
      have hC_le2 : ∀ x ∈ R, (Cset.filter (G.Adj x)).card ≤ 2 := fun x hx => by
        rw [hC_contact x]; exact h2c x hx
      refine ⟨P, A, B, Finset.disjoint_union_left.mpr ⟨hCA, hP'A⟩,
        Finset.disjoint_union_left.mpr ⟨hCB, hP'B⟩, hAB, ?_, hAind, hBind, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc P ∪ A ∪ B = Cset ∪ (P' ∪ A ∪ B) := by simp only [P, Finset.union_assoc]
          _ = Cset ∪ R' := by rw [hR'eq]
          _ = R := Finset.union_sdiff_of_subset hC_sub
      · have h1 : inducedEdges2 G Cset ≤ 2 * l := by
          calc inducedEdges2 G Cset = ∑ x ∈ Cset, (Cset.filter (G.Adj x)).card := rfl
            _ ≤ ∑ _x ∈ Cset, 2 := Finset.sum_le_sum fun x hx => hC_le2 x (hC_sub hx)
            _ = 2 * l := by simp [hC_card, mul_comm]
        have hP'_sub : P' ⊆ R := by
          intro x hx
          have : x ∈ R' := by rw [← hR'eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
          exact Finset.sdiff_subset this
        have h2 : crossEdges G Cset P' ≤ 2 * P'.card := by
          rw [crossEdges_comm]
          calc crossEdges G P' Cset = ∑ x ∈ P', (Cset.filter (G.Adj x)).card := rfl
            _ ≤ ∑ _x ∈ P', 2 := Finset.sum_le_sum fun x hx => hC_le2 x (hP'_sub hx)
            _ = 2 * P'.card := by simp [mul_comm]
        rw [inducedEdges2_union G hCP', hP_card]
        nlinarith
      · have hA_sub : A ⊆ R := by
          intro x hx
          have : x ∈ R' := by rw [← hR'eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
          exact Finset.sdiff_subset this
        have hCA_e : crossEdges G Cset A ≤ 2 * A.card := by
          rw [crossEdges_comm]
          calc crossEdges G A Cset = ∑ x ∈ A, (Cset.filter (G.Adj x)).card := rfl
            _ ≤ ∑ _x ∈ A, 2 := Finset.sum_le_sum fun x hx => hC_le2 x (hA_sub hx)
            _ = 2 * A.card := by simp [mul_comm]
        rw [crossEdges_union_left G hCP', hP_card]
        nlinarith
      · have hB_sub : B ⊆ R := by
          intro x hx
          have : x ∈ R' := by rw [← hR'eq]; exact Finset.mem_union_right _ hx
          exact Finset.sdiff_subset this
        have hCB_e : crossEdges G Cset B ≤ 2 * B.card := by
          rw [crossEdges_comm]
          calc crossEdges G B Cset = ∑ x ∈ B, (Cset.filter (G.Adj x)).card := rfl
            _ ≤ ∑ _x ∈ B, 2 := Finset.sum_le_sum fun x hx => hC_le2 x (hB_sub hx)
            _ = 2 * B.card := by simp [mul_comm]
        rw [crossEdges_union_left G hCP', hP_card]
        nlinarith
      · intro y
        have hCy : 2 * (Cset.filter (G.Adj y)).card ≤ l := by
          rw [hC_contact y]
          have hhalf := indep_contacts_le_half_cycle G htf hc y
          omega
        have hPy : (P.filter (G.Adj y)).card =
            (Cset.filter (G.Adj y)).card + (P'.filter (G.Adj y)).card := by
          rw [Finset.filter_union, Finset.card_union_of_disjoint
            (hCP'.mono (fun _ hx => (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).1))]
        have := hhalf' y
        rw [hPy, hP_card]
        omega
      · intro hPemp
        exfalso
        have hC_emp : Cset = ∅ := Finset.subset_empty.mp (hPemp ▸ Finset.subset_union_left)
        have := congrArg Finset.card hC_emp
        rw [hC_card, Finset.card_empty] at this
        omega
      · intro _; rw [hP_card]; omega

/-- **Minimum-Degree Odd-Girth Bound:**
If `v` has minimum degree in `G`, `G` is triangle-free, and `univ \ N(v)` is non-2-colorable
with odd girth at least `L ≥ 3`, then `(L + 5) * deg(v) ≤ 4 * |V|`. -/
theorem odd_girth_min_deg_bound (htf : G.CliqueFree 3) (L : ℕ) (_hL3 : 3 ≤ L) (v : V)
    (hmin_deg : ∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card)
    (hnot2 : ¬ (G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).Colorable 2)
    (hgirth : ∀ m : ℕ, ∀ c : Fin m → V,
      IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → L ≤ m) :
    (L + 5) * (G.neighborFinset v).card ≤ 4 * Fintype.card V := by
  let I := G.neighborFinset v
  let X := Finset.univ \ I
  obtain ⟨l, c, hc, _, h2c⟩ := exists_shortest_odd_cycle_of_not_colorable2 G htf X hnot2
  have hLl : L ≤ l := hgirth l c hc
  have hodd : l % 2 = 1 := Nat.odd_iff.mp hc.odd_len
  let Cset : Finset V := Finset.univ.image c
  have hC_card : Cset.card = l :=
    (Finset.card_image_of_injective Finset.univ hc.inj).trans (Fintype.card_fin l)
  have hC_contact : ∀ x : V, (Cset.filter (G.Adj x)).card =
      (Finset.univ.filter fun i : Fin l => G.Adj x (c i)).card := by
    intro x
    have himg : (Finset.univ.filter fun i : Fin l => G.Adj x (c i)).image c =
        Cset.filter (G.Adj x) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Cset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hc.inj]
  have hI_bound : crossEdges G I Cset ≤ I.card * ((l - 1) / 2) := by
    calc crossEdges G I Cset = ∑ y ∈ I, (Cset.filter (G.Adj y)).card := rfl
      _ ≤ ∑ _y ∈ I, (l - 1) / 2 := Finset.sum_le_sum fun y _ => by
        rw [hC_contact y]; exact indep_contacts_le_half_cycle G htf hc y
      _ = I.card * ((l - 1) / 2) := by simp
  have hX_bound : crossEdges G X Cset ≤ 2 * X.card := by
    calc crossEdges G X Cset = ∑ x ∈ X, (Cset.filter (G.Adj x)).card := rfl
      _ ≤ ∑ _x ∈ X, 2 := Finset.sum_le_sum fun x hx => by
        rw [hC_contact x]; exact h2c x hx
      _ = 2 * X.card := by simp [mul_comm]
  have hC_deg_sum : l * I.card ≤ crossEdges G Finset.univ Cset := by
    have hlow : l * I.card ≤ ∑ z ∈ Cset, (G.neighborFinset z).card := by
      calc l * I.card = ∑ _z ∈ Cset, (G.neighborFinset v).card := by simp [I, hC_card]
        _ ≤ ∑ z ∈ Cset, (G.neighborFinset z).card := Finset.sum_le_sum fun z _ => hmin_deg z
    have hswap : crossEdges G Finset.univ Cset = ∑ z ∈ Cset, (G.neighborFinset z).card := by
      rw [crossEdges_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
    omega
  have hpart : crossEdges G Finset.univ Cset = crossEdges G I Cset + crossEdges G X Cset := by
    have huniv : I ∪ X = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    rw [← huniv, crossEdges_union_left G disjoint_sdiff_self_right]
  have hcard_part : I.card + X.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  have h2half : 2 * ((l - 1) / 2) = l - 1 := by omega
  have hl_bound : (l + 5) * I.card ≤ 4 * Fintype.card V := by
    have h_ineq : 2 * (l * I.card) ≤ I.card * (l - 1) + 4 * X.card := by
      calc 2 * (l * I.card) ≤ 2 * (crossEdges G I Cset + crossEdges G X Cset) := by omega
        _ ≤ 2 * (I.card * ((l - 1) / 2)) + 4 * X.card := by omega
        _ = I.card * (2 * ((l - 1) / 2)) + 4 * X.card := by ring
        _ = I.card * (l - 1) + 4 * X.card := by rw [h2half]
    have h1 : l ≥ 1 := by omega
    zify [h1] at h_ineq ⊢
    nlinarith [show (X.card : ℤ) = (Fintype.card V : ℤ) - (I.card : ℤ) by omega]
  have : (L + 5) * I.card ≤ (l + 5) * I.card := Nat.mul_le_mul_right _ (by omega)
  exact this.trans hl_bound

omit [Fintype V] in
lemma powersetCard_mem_mul_card (P : Finset V) (q : ℕ) {u : V} (hu : u ∈ P) :
    ((P.powersetCard q).filter (fun Q => u ∈ Q)).card * P.card = q * Nat.choose P.card q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hemp : (P.powersetCard 0).filter (fun Q => u ∈ Q) = ∅ := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
      intro hQ huQ
      have h0 := Finset.card_eq_zero.mp hQ.2
      subst h0; simp at huQ
    rw [hemp, Finset.card_empty]; simp
  · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    have h1 : 1 ≤ P.card := Finset.card_pos.mpr ⟨u, hu⟩
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.card ≠ 0)
    have hbij : ((P.powersetCard (q' + 1)).filter (fun Q => u ∈ Q)).card =
        ((P.erase u).powersetCard q').card := by
      refine Finset.card_bij (fun Q _ => Q.erase u) (fun Q hQ => ?_)
        (fun Q₁ hQ₁ Q₂ hQ₂ heq => ?_) (fun R hR => ?_)
      · obtain ⟨hQP, huQ⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hQP
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase u hsub, ?_⟩
        rw [Finset.card_erase_of_mem huQ, hcard]; simp
      · obtain ⟨_, hu₁⟩ := Finset.mem_filter.mp hQ₁
        obtain ⟨_, hu₂⟩ := Finset.mem_filter.mp hQ₂
        rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, heq]
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hR
        have huR : u ∉ R := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        refine ⟨insert u R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self u R⟩, Finset.erase_insert huR⟩
        · exact Finset.insert_subset_iff.mpr ⟨hu, hsub.trans (Finset.erase_subset u P)⟩
        · rw [Finset.card_insert_of_notMem huR, hcard]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hu, hp']
    simp only [Nat.add_one_sub_one]
    have hch := Nat.add_one_mul_choose_eq p' q'
    linarith

omit [Fintype V] in
lemma powersetCard_pair_mul_card (P : Finset V) (q : ℕ) {u v : V} (hu : u ∈ P) (hv : v ∈ P)
    (huv : u ≠ v) :
    ((P.powersetCard q).filter (fun Q => u ∈ Q ∧ v ∈ Q)).card * P.card * (P.card - 1) =
      q * (q - 1) * Nat.choose P.card q := by
  by_cases hq2 : q < 2
  · have hq0 : q * (q - 1) = 0 := by
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> simp
    have hemp : (P.powersetCard q).filter (fun Q => u ∈ Q ∧ v ∈ Q) = ∅ := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
      intro hQ huQ hvQ
      have hsub : ({u, v} : Finset V) ⊆ Q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact huQ
        · rw [Finset.mem_singleton.mp hw']; exact hvQ
      have := (Finset.card_le_card hsub).trans_eq hQ.2
      rw [Finset.card_pair huv] at this
      omega
    rw [hemp, Finset.card_empty, hq0]; simp
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
    have h2 : 2 ≤ P.card := by
      have hsub : ({u, v} : Finset V) ⊆ P := Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
      simpa [Finset.card_pair huv] using Finset.card_le_card hsub
    obtain ⟨p', hp'⟩ : ∃ p', P.card = p' + 2 := ⟨P.card - 2, by omega⟩
    have hbij : ((P.powersetCard (q' + 2)).filter (fun Q => u ∈ Q ∧ v ∈ Q)).card =
        (((P.erase u).erase v).powersetCard q').card := by
      refine Finset.card_bij (fun Q _ => (Q.erase u).erase v) (fun Q hQ => ?_)
        (fun Q₁ hQ₁ Q₂ hQ₂ heq => ?_) (fun R hR => ?_)
      · obtain ⟨hQP, huQ, hvQ⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hQP
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hsub), ?_⟩
        have hvQe : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvQ⟩
        rw [Finset.card_erase_of_mem hvQe, Finset.card_erase_of_mem huQ, hcard]
        omega
      · obtain ⟨_, hu₁, hv₁⟩ := Finset.mem_filter.mp hQ₁
        obtain ⟨_, hu₂, hv₂⟩ := Finset.mem_filter.mp hQ₂
        have hv₁' : v ∈ Q₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv₁⟩
        have hv₂' : v ∈ Q₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv₂⟩
        have he1 : Q₁.erase u = Q₂.erase u := by
          rw [← Finset.insert_erase hv₁', ← Finset.insert_erase hv₂', heq]
        rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, he1]
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hR
        have hvR : v ∉ R := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        have huR : u ∉ insert v R := by
          intro h
          rcases Finset.mem_insert.mp h with h' | h'
          · exact huv h'
          · exact (Finset.mem_erase.mp (Finset.erase_subset v _ (hsub h'))).1 rfl
        refine ⟨insert u (insert v R), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self u _, Finset.mem_insert_of_mem (Finset.mem_insert_self v R)⟩, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨hu, Finset.insert_subset_iff.mpr ⟨hv,
            hsub.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u P))⟩⟩
        · rw [Finset.card_insert_of_notMem huR, Finset.card_insert_of_notMem hvR, hcard]
        · rw [Finset.erase_insert huR, Finset.erase_insert hvR]
    have hvPe : v ∈ P.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hvPe, Finset.card_erase_of_mem hu, hp']
    have hch1 := Nat.add_one_mul_choose_eq p' q'
    have hch2 := Nat.add_one_mul_choose_eq (p' + 1) (q' + 1)
    have hsub1 : p' + 2 - 1 = p' + 1 := by omega
    have hsub2 : p' + 1 - 1 = p' := by omega
    have hqsub : q' + 2 - 1 = q' + 1 := by omega
    rw [hsub1, hsub2, hqsub]
    calc p'.choose q' * (p' + 2) * (p' + 1)
        = (p' + 2) * ((p' + 1) * p'.choose q') := by ring
      _ = (p' + 2) * ((p' + 1).choose (q' + 1) * (q' + 1)) := by rw [hch1]
      _ = (q' + 1) * ((p' + 1 + 1) * (p' + 1).choose (q' + 1)) := by ring
      _ = (q' + 1) * ((p' + 1 + 1).choose (q' + 1 + 1) * (q' + 1 + 1)) := by rw [hch2]
      _ = (q' + 2) * (q' + 1) * (p' + 2).choose (q' + 2) := by ring

omit [Fintype V] in
lemma sum_powersetCard_crossEdges (P A : Finset V) (q : ℕ) :
    P.card * ∑ Q ∈ P.powersetCard q, crossEdges G Q A =
      q * Nat.choose P.card q * crossEdges G P A := by
  have h1 : ∀ Q ∈ P.powersetCard q,
      crossEdges G Q A = ∑ u ∈ P, if u ∈ Q then (A.filter (G.Adj u)).card else 0 := by
    intro Q hQ
    have hQP := (Finset.mem_powersetCard.mp hQ).1
    simp only [crossEdges]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQP]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  simp only [crossEdges, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.mul_sum]
  have hsum : (∑ Q ∈ P.powersetCard q, if u ∈ Q then (A.filter (G.Adj u)).card else 0) =
      ((P.powersetCard q).filter (fun Q => u ∈ Q)).card * (A.filter (G.Adj u)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hsum, ← mul_assoc, mul_comm P.card, powersetCard_mem_mul_card P q hu]

omit [Fintype V] in
lemma sum_powersetCard_inducedEdges2 (P : Finset V) (q : ℕ) :
    P.card * (P.card - 1) * ∑ Q ∈ P.powersetCard q, inducedEdges2 G Q =
      q * (q - 1) * Nat.choose P.card q * inducedEdges2 G P := by
  have h1 : ∀ Q ∈ P.powersetCard q,
      inducedEdges2 G Q = ∑ u ∈ P, ∑ v ∈ P,
        if u ∈ Q ∧ v ∈ Q then (if G.Adj u v then 1 else 0) else 0 := by
    intro Q hQ
    have hQP := (Finset.mem_powersetCard.mp hQ).1
    simp only [inducedEdges2]
    have hinner : ∀ u : V, (Q.filter (G.Adj u)).card =
        ∑ v ∈ P, if v ∈ Q then (if G.Adj u v then 1 else 0) else 0 := by
      intro u
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQP,
        Finset.card_filter]
    have houter : (∑ u ∈ Q, (Q.filter (G.Adj u)).card) =
        ∑ u ∈ P, if u ∈ Q then (Q.filter (G.Adj u)).card else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQP]
    rw [houter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huQ : u ∈ Q
    · rw [if_pos huQ, hinner u]
      refine Finset.sum_congr rfl fun v _ => by simp [huQ]
    · rw [if_neg huQ]
      symm
      exact Finset.sum_eq_zero fun v _ => by simp [huQ]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : inducedEdges2 G P = ∑ u ∈ P, ∑ v ∈ P, if G.Adj u v then 1 else 0 := by
    simp only [inducedEdges2]
    exact Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
  rw [h2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases hadj : G.Adj u v
  · have huv : u ≠ v := G.ne_of_adj hadj
    have hsum : (∑ Q ∈ P.powersetCard q, if u ∈ Q ∧ v ∈ Q then (if G.Adj u v then 1 else 0) else 0) =
        ((P.powersetCard q).filter (fun Q => u ∈ Q ∧ v ∈ Q)).card := by
      simp only [if_pos hadj, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum, if_pos hadj, mul_one, mul_comm (P.card * (P.card - 1)), ← mul_assoc]
    exact powersetCard_pair_mul_card P q hu hv huv
  · simp [if_neg hadj]

private lemma neither_budget_15 (D r : ℝ) (hd : D ≤ 1 / 5) (hr : 0 ≤ r) :
    r * (1 - D) / 15 + (D - r) * (2 / 5 + r / 2) / 4 ≤ 1 / 50 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1 / 5 - D by linarith)
    (show 0 ≤ 1 / 10 + r * (1 / 8 - 1 / 15) by linarith), sq_nonneg r, hr]

private noncomputable def cost13 (D r M : ℝ) : ℝ :=
  r * (1 - D) / 13 + (D - r) * (M + r / 2) / 4

private lemma slope_budget_13 (D r : ℝ) (hr : 0 ≤ r) (h : D ≤ 1 / 5 + 7 * r / 52) :
    cost13 D r (2 / 5) ≤ 1 / 50 := by
  unfold cost13
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 1 / 10 + r * (1 / 8 - 1 / 13) by linarith), sq_nonneg r]

private lemma smallPacking_budget_13 (D r : ℝ) (hd : D ≤ 2 / 9) (hr : 1 / 10 ≤ r) :
    cost13 D r (2 / 5) ≤ 1 / 50 := by
  unfold cost13
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ 1 / 10 + r * (1 / 8 - 1 / 13) by linarith),
    mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r + 1 / 10 by linarith), hr]

private lemma neighborMean_budget_13 (D r : ℝ) (hd : D ≤ 2 / 9) (hr : 0 ≤ r) :
    cost13 D r (9 / 25) ≤ 1 / 50 := by
  unfold cost13
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ 9 / 100 + r * (1 / 8 - 1 / 13) by linarith), sq_nonneg r, hr]

omit [Fintype V] in
private lemma infeasible_shore_of_girth (L : ℕ) (hL13 : 13 ≤ L) (h : ℕ)
    (P A : Finset V) (hPA : Disjoint P A)
    (hAind : G.IsIndepSet (A : Set V))
    (hPP : L * inducedEdges2 G P ≤ 2 * P.card ^ 2)
    (hPA_e : L * crossEdges G P A ≤ 2 * P.card * A.card)
    (hLP : L ≤ P.card) (hAh : A.card < h)
    (hbad : ∀ S : Finset V, S.card = h → 50 * (G.induce (S : Set V)).edgeSet.ncard > (2 * h) ^ 2) :
    A.card + P.card < h := by
  by_contra hge
  have hfeas : h ≤ A.card + P.card := by omega
  let q := h - A.card
  have hqp : q ≤ P.card := by omega
  have hP2 : 2 ≤ P.card := by omega
  have hP_pos : 0 < P.card := by omega
  have hP1_pos : 0 < P.card - 1 := by omega
  have hchoose_pos : 0 < Nat.choose P.card q := Nat.choose_pos hqp
  have hne : (P.powersetCard q).Nonempty :=
    Finset.card_pos.mp (by simpa [Finset.card_powersetCard] using hchoose_pos)
  have hpt : ∀ Q ∈ P.powersetCard q, 25 * inducedEdges2 G (A ∪ Q) > 4 * h ^ 2 := by
    intro Q hQ
    obtain ⟨hQP, hQcard⟩ := Finset.mem_powersetCard.mp hQ
    have hdisj : Disjoint A Q := hPA.symm.mono_right hQP
    have hcard : (A ∪ Q).card = h := by
      rw [Finset.card_union_of_disjoint hdisj, hQcard]; omega
    have hb := hbad (A ∪ Q) hcard
    have h4h : (2 * h) ^ 2 = 4 * h ^ 2 := by ring
    rw [inducedEdges2_eq_twice_ncard]
    omega
  have hlow : Nat.choose P.card q * (4 * h ^ 2) <
      25 * ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q) := by
    rw [← Finset.card_powersetCard q P, Finset.mul_sum]
    calc (P.powersetCard q).card * (4 * h ^ 2)
        = ∑ _Q ∈ P.powersetCard q, (4 * h ^ 2) := by simp
      _ < ∑ Q ∈ P.powersetCard q, 25 * inducedEdges2 G (A ∪ Q) :=
          Finset.sum_lt_sum (fun Q hQ => Nat.le_of_lt (hpt Q hQ))
            ⟨hne.choose, hne.choose_spec, hpt _ hne.choose_spec⟩
  have hlow2 : Nat.choose P.card q * (50 * h ^ 2) <
      25 * (L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q)) := by
    have h1 : 1 ≤ h ^ 2 := by nlinarith
    have h4L : 50 * h ^ 2 < 4 * L * h ^ 2 := by nlinarith
    have hLlow : L * (Nat.choose P.card q * (4 * h ^ 2)) <
        L * (25 * ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q)) :=
      Nat.mul_lt_mul_of_pos_left hlow (by omega)
    have : Nat.choose P.card q * (50 * h ^ 2) < Nat.choose P.card q * (4 * L * h ^ 2) :=
      Nat.mul_lt_mul_of_pos_left h4L hchoose_pos
    nlinarith
  have hsplit : ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q) =
      2 * ∑ Q ∈ P.powersetCard q, crossEdges G Q A +
        ∑ Q ∈ P.powersetCard q, inducedEdges2 G Q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hdisj : Disjoint A Q := hPA.symm.mono_right (Finset.mem_powersetCard.mp hQ).1
    rw [inducedEdges2_union G hdisj, inducedEdges2_eq_zero_of_isIndepSet G hAind, crossEdges_comm]
    omega
  have hcross_ub : L * ∑ Q ∈ P.powersetCard q, crossEdges G Q A ≤
      Nat.choose P.card q * (2 * q * A.card) := by
    have h1 : P.card * (L * ∑ Q ∈ P.powersetCard q, crossEdges G Q A) =
        q * Nat.choose P.card q * (L * crossEdges G P A) := by
      have := sum_powersetCard_crossEdges G P A q
      nlinarith
    have h2 : q * Nat.choose P.card q * (L * crossEdges G P A) ≤
        q * Nat.choose P.card q * (2 * P.card * A.card) :=
      Nat.mul_le_mul_left _ hPA_e
    have h3 : P.card * (L * ∑ Q ∈ P.powersetCard q, crossEdges G Q A) ≤
        P.card * (Nat.choose P.card q * (2 * q * A.card)) := by
      calc P.card * (L * ∑ Q ∈ P.powersetCard q, crossEdges G Q A)
          ≤ q * Nat.choose P.card q * (2 * P.card * A.card) := h1 ▸ h2
        _ = P.card * (Nat.choose P.card q * (2 * q * A.card)) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hP_pos
  have hind_ub : L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G Q ≤
      Nat.choose P.card q * (2 * q ^ 2) := by
    have h1 : P.card * (P.card - 1) * (L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G Q) =
        q * (q - 1) * Nat.choose P.card q * (L * inducedEdges2 G P) := by
      have := sum_powersetCard_inducedEdges2 G P q
      nlinarith
    have hqp1 : (q - 1) * P.card ≤ q * (P.card - 1) := by
      zify [hP_pos]
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rw [hq0]; simp
      · zify [hqpos]; nlinarith
    have h2 : q * (q - 1) * Nat.choose P.card q * (L * inducedEdges2 G P) ≤
        P.card * (P.card - 1) * (Nat.choose P.card q * (2 * q ^ 2)) := by
      calc q * (q - 1) * Nat.choose P.card q * (L * inducedEdges2 G P)
          ≤ q * (q - 1) * Nat.choose P.card q * (2 * P.card ^ 2) := Nat.mul_le_mul_left _ hPP
        _ = 2 * q * P.card * Nat.choose P.card q * ((q - 1) * P.card) := by ring
        _ ≤ 2 * q * P.card * Nat.choose P.card q * (q * (P.card - 1)) :=
            Nat.mul_le_mul_left _ hqp1
        _ = P.card * (P.card - 1) * (Nat.choose P.card q * (2 * q ^ 2)) := by ring
    exact Nat.le_of_mul_le_mul_left (h1 ▸ h2) (Nat.mul_pos hP_pos hP1_pos)
  have hup : L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q) ≤
      Nat.choose P.card q * (2 * h ^ 2) := by
    rw [hsplit]
    have hqh : q + A.card = h := by omega
    have h_alg : 2 * q ^ 2 + 4 * q * A.card ≤ 2 * h ^ 2 := by
      have : (q + A.card) ^ 2 = h ^ 2 := by rw [hqh]
      nlinarith only [this, sq_nonneg A.card]
    calc L * (2 * ∑ Q ∈ P.powersetCard q, crossEdges G Q A + ∑ Q ∈ P.powersetCard q, inducedEdges2 G Q)
        = 2 * (L * ∑ Q ∈ P.powersetCard q, crossEdges G Q A) +
            L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G Q := by ring
      _ ≤ 2 * (Nat.choose P.card q * (2 * q * A.card)) + Nat.choose P.card q * (2 * q ^ 2) :=
            add_le_add (Nat.mul_le_mul_left 2 hcross_ub) hind_ub
      _ = Nat.choose P.card q * (2 * q ^ 2 + 4 * q * A.card) := by ring
      _ ≤ Nat.choose P.card q * (2 * h ^ 2) := Nat.mul_le_mul_left _ h_alg
  have hup' : 25 * (L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q)) ≤
      Nat.choose P.card q * (50 * h ^ 2) := by
    calc 25 * (L * ∑ Q ∈ P.powersetCard q, inducedEdges2 G (A ∪ Q))
        ≤ 25 * (Nat.choose P.card q * (2 * h ^ 2)) := Nat.mul_le_mul_left 25 hup
      _ = Nat.choose P.card q * (50 * h ^ 2) := by ring
  omega

private lemma core_real_finish (L h p d M_sum n : ℝ)
    (hn_eq : n = 2 * h) (hn_pos : 0 < n) (hL_pos : 0 < L) (hd_pos : 0 < d) (hs_pos : 0 < d - p)
    (hpoly : L * (d - p) * d * (2 * h) ^ 2 <
      50 * (p * (2 * h - d) * (d - p) * d + L * (d - p) ^ 2 * M_sum / 4 + L * (d - p) ^ 2 * d * p / 8)) :
    (1 / 50 : ℝ) < (p / n) * (1 - d / n) / L + (d / n - p / n) * (M_sum / (d * n) + (p / n) / 2) / 4 := by
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hdn_ne : d * n ≠ 0 := mul_ne_zero hd_ne hn_ne
  have htarget : 50 * L * (d - p) * d * n ^ 2 *
      ((p / n) * (1 - d / n) / L + (d / n - p / n) * (M_sum / (d * n) + (p / n) / 2) / 4) =
      50 * (p * (n - d) * (d - p) * d + L * (d - p) ^ 2 * M_sum / 4 + L * (d - p) ^ 2 * d * p / 8) := by
    field_simp
    ring
  have hden_pos : 0 < 50 * L * (d - p) * d * n ^ 2 := by positivity
  rw [hn_eq] at htarget
  have hfinal : 50 * L * (d - p) * d * n ^ 2 * (1 / 50 : ℝ) <
      50 * L * (d - p) * d * n ^ 2 *
        ((p / n) * (1 - d / n) / L + (d / n - p / n) * (M_sum / (d * n) + (p / n) / 2) / 4) := by
    rw [hn_eq, htarget]
    linarith only [hpoly]
  exact lt_of_mul_lt_mul_left hfinal (le_of_lt hden_pos)

set_option maxHeartbeats 800000 in
/-- **Core Odd-Girth Mixture Inequality (`L ≥ 13`):**
Under `htf`, `heven`, `5α < 2n`, `50 * e(G[S]) > n²` for halves, `¬ G.Colorable 3`, and
odd girth `≥ L ≥ 13` in `univ \ N(v)`, peeling cycles yields `p = |P|` with `L ≤ p < d(v)`
and `(1/50 : ℝ) < r * (1 - D) / L + (D - r) * (M + r / 2) / 4`. -/
theorem odd_girth_core_ineq (htf : G.CliqueFree 3) (heven : Even (Fintype.card V))
    (hindep : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 2 * Fintype.card V)
    (hbad : ∀ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V →
      50 * (G.induce (S : Set V)).edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3) (v : V) (L : ℕ) (hL13 : 13 ≤ L)
    (hgirth : ∀ m : ℕ, ∀ c : Fin m → V,
      IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → L ≤ m) :
    ∃ p : ℕ, L ≤ p ∧ p < (G.neighborFinset v).card ∧
      let n : ℝ := Fintype.card V
      let D : ℝ := ((G.neighborFinset v).card : ℝ) / n
      let r : ℝ := (p : ℝ) / n
      let M : ℝ := ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) /
        (((G.neighborFinset v).card : ℝ) * n)
      (1 / 50 : ℝ) < r * (1 - D) / (L : ℝ) + (D - r) * (M + r / 2) / 4 := by
  obtain ⟨h, hh⟩ := heven
  have hnh : Fintype.card V = 2 * h := by omega
  have hbad_half : ∀ S : Finset V, S.card = h →
      50 * (G.induce (S : Set V)).edgeSet.ncard > (2 * h) ^ 2 := fun S hS => by
    have hb := hbad S (by omega)
    rwa [hnh] at hb
  let I := G.neighborFinset v
  let X := Finset.univ \ I
  have hIind : G.IsIndepSet (I : Set V) := isIndepSet_neighborFinset G htf v
  have hXnot2 : ¬ (G.induce (X : Set V)).Colorable 2 :=
    not_colorable2_sdiff_neighborFinset G htf hnot3 v
  obtain ⟨P, A, B, hPA, hPB, hAB, hXeq, hAind, hBind, hPP, hPA_e, hPB_e, hPdeg, hPemp, hPL⟩ :=
    cycle_packing_decomposition G htf L (by omega) X.card X rfl hgirth
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hXnot2 (hPemp hemp)
  have hLP : L ≤ P.card := hPL hPne
  have hAh : A.card < h := by
    have := hindep A hAind; omega
  have hBh : B.card < h := by
    have := hindep B hBind; omega
  have hA_infeas : A.card + P.card < h :=
    infeasible_shore_of_girth G L hL13 h P A hPA hAind hPP hPA_e hLP hAh hbad_half
  have hB_infeas : B.card + P.card < h :=
    infeasible_shore_of_girth G L hL13 h P B hPB hBind hPP hPB_e hLP hBh hbad_half
  let u := h - P.card - A.card
  let w := h - P.card - B.card
  let d := I.card
  let p := P.card
  have hcard_X : p + A.card + B.card = 2 * h - d := by
    have h1 : P.card + A.card + B.card = X.card := by
      rw [← Finset.card_union_of_disjoint hPA,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPB, hAB⟩),
        hXeq]
    have h2 : d + X.card = 2 * h := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hnh]
    omega
  have hu_pos : 1 ≤ u := by omega
  have hw_pos : 1 ≤ w := by omega
  have huw_sum : u + w + p = d := by omega
  have hp_lt_d : p < d := by omega
  have hu_le_d : u ≤ d := by omega
  have hw_le_d : w ≤ d := by omega
  have hdisj_PI : Disjoint P I := by
    have hPI' : P ⊆ X := by rw [← hXeq]; exact Finset.subset_union_left.trans Finset.subset_union_left
    exact Finset.disjoint_of_subset_left hPI' disjoint_sdiff_self_left
  have hdisj_AI : Disjoint A I := by
    have hAI' : A ⊆ X := by rw [← hXeq]; exact Finset.subset_union_right.trans Finset.subset_union_left
    exact Finset.disjoint_of_subset_left hAI' disjoint_sdiff_self_left
  have hdisj_BI : Disjoint B I := by
    have hBI' : B ⊆ X := by rw [← hXeq]; exact Finset.subset_union_right
    exact Finset.disjoint_of_subset_left hBI' disjoint_sdiff_self_left
  have hmix_side : ∀ (S0 : Finset V) (q : ℕ),
      Disjoint P S0 → Disjoint S0 I → G.IsIndepSet (S0 : Set V) →
      q ≤ d → P.card + S0.card + q = h →
      (2 * (h : ℝ)) ^ 2 * (d : ℝ) <
        25 * ((d : ℝ) * ((inducedEdges2 G P + 2 * crossEdges G P S0 : ℕ) : ℝ) +
          2 * (q : ℝ) * ((crossEdges G I P + crossEdges G I S0 : ℕ) : ℝ)) := by
    intro S0 q hPS0 hS0I hS0ind hqd hsum_h
    have hch_pos : 0 < Nat.choose d q := Nat.choose_pos hqd
    have hne : (I.powersetCard q).Nonempty :=
      Finset.card_pos.mp (by simpa [Finset.card_powersetCard] using hch_pos)
    have hpt : ∀ Iq ∈ I.powersetCard q, (2 * h) ^ 2 < 25 * inducedEdges2 G (P ∪ S0 ∪ Iq) := by
      intro Iq hIq
      obtain ⟨hIqI, hIq_card⟩ := Finset.mem_powersetCard.mp hIq
      have hPIq : Disjoint P Iq := hdisj_PI.mono_right hIqI
      have hS0Iq : Disjoint S0 Iq := hS0I.mono_right hIqI
      have hcard : (P ∪ S0 ∪ Iq).card = h := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPIq, hS0Iq⟩),
          Finset.card_union_of_disjoint hPS0, hIq_card, hsum_h]
      have hb := hbad_half (P ∪ S0 ∪ Iq) hcard
      rw [inducedEdges2_eq_twice_ncard]
      omega
    have hlow_sum : Nat.choose d q * (2 * h) ^ 2 <
        25 * ∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) := by
      rw [← Finset.card_powersetCard q I, Finset.mul_sum]
      calc (I.powersetCard q).card * (2 * h) ^ 2
          = ∑ _Iq ∈ I.powersetCard q, (2 * h) ^ 2 := by simp
        _ < ∑ Iq ∈ I.powersetCard q, 25 * inducedEdges2 G (P ∪ S0 ∪ Iq) :=
            Finset.sum_lt_sum (fun Iq hIq => Nat.le_of_lt (hpt Iq hIq))
              ⟨hne.choose, hne.choose_spec, hpt _ hne.choose_spec⟩
    have hsum_eq : d * ∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) =
        Nat.choose d q * (d * (inducedEdges2 G P + 2 * crossEdges G P S0) +
          2 * q * (crossEdges G I P + crossEdges G I S0)) := by
      have hpt_eq : ∀ Iq ∈ I.powersetCard q,
          inducedEdges2 G (P ∪ S0 ∪ Iq) =
            (inducedEdges2 G P + 2 * crossEdges G P S0) +
              2 * (crossEdges G Iq P + crossEdges G Iq S0) := by
        intro Iq hIq
        have hIqI := (Finset.mem_powersetCard.mp hIq).1
        have hPIq : Disjoint P Iq := hdisj_PI.mono_right hIqI
        have hS0Iq : Disjoint S0 Iq := hS0I.mono_right hIqI
        have hIqind : G.IsIndepSet (Iq : Set V) := hIind.mono (Finset.coe_subset.mpr hIqI)
        rw [inducedEdges2_union3 G hPS0 hPIq hS0Iq,
          inducedEdges2_eq_zero_of_isIndepSet G hS0ind,
          inducedEdges2_eq_zero_of_isIndepSet G hIqind,
          crossEdges_comm G P Iq, crossEdges_comm G S0 Iq]
        omega
      rw [Finset.sum_congr rfl hpt_eq, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_powersetCard, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hP_avg := sum_powersetCard_crossEdges G I P q
      have hS0_avg := sum_powersetCard_crossEdges G I S0 q
      change I.card * _ = _ at hP_avg hS0_avg
      nlinarith
    have hch_posR : (0 : ℝ) < Nat.choose d q := by positivity
    have hlowR : (Nat.choose d q : ℝ) * (2 * (h : ℝ)) ^ 2 <
        25 * ((∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) : ℕ) : ℝ) := by
      exact_mod_cast hlow_sum
    have hsumR : (d : ℝ) * ((∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) : ℕ) : ℝ) =
        (Nat.choose d q : ℝ) * ((d : ℝ) * ((inducedEdges2 G P + 2 * crossEdges G P S0 : ℕ) : ℝ) +
          2 * (q : ℝ) * ((crossEdges G I P + crossEdges G I S0 : ℕ) : ℝ)) := by
      exact_mod_cast hsum_eq
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hmul_d : (d : ℝ) * ((Nat.choose d q : ℝ) * (2 * (h : ℝ)) ^ 2) <
        (d : ℝ) * (25 * ((∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left hlowR hd_posR
    have hlhs : (d : ℝ) * ((Nat.choose d q : ℝ) * (2 * (h : ℝ)) ^ 2) =
        (Nat.choose d q : ℝ) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) := by ring
    have hrhs : (d : ℝ) * (25 * ((∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) : ℕ) : ℝ)) =
        (Nat.choose d q : ℝ) * (25 * ((d : ℝ) * ((inducedEdges2 G P + 2 * crossEdges G P S0 : ℕ) : ℝ) +
          2 * (q : ℝ) * ((crossEdges G I P + crossEdges G I S0 : ℕ) : ℝ))) := by
      calc (d : ℝ) * (25 * ((∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) : ℕ) : ℝ))
          = 25 * ((d : ℝ) * ((∑ Iq ∈ I.powersetCard q, inducedEdges2 G (P ∪ S0 ∪ Iq) : ℕ) : ℝ)) := by ring
        _ = 25 * ((Nat.choose d q : ℝ) * ((d : ℝ) * ((inducedEdges2 G P + 2 * crossEdges G P S0 : ℕ) : ℝ) +
              2 * (q : ℝ) * ((crossEdges G I P + crossEdges G I S0 : ℕ) : ℝ))) := by rw [hsumR]
        _ = _ := by ring
    rw [hlhs, hrhs] at hmul_d
    exact lt_of_mul_lt_mul_left hmul_d (le_of_lt hch_posR)
  have hA_mix := hmix_side A u hPA hdisj_AI hAind hu_le_d (by omega)
  have hB_mix := hmix_side B w hPB hdisj_BI hBind hw_le_d (by omega)
  have hMsum_eq : crossEdges G I P + crossEdges G I A + crossEdges G I B =
      ∑ y ∈ I, (G.neighborFinset y).card :=
    crossEdges_partition_sdiff G I P A B hIind hPA hPB hAB hXeq
  have hIP_le : 2 * crossEdges G I P ≤ d * p := by
    calc 2 * crossEdges G I P = ∑ y ∈ I, 2 * (P.filter (G.Adj y)).card := by
          simp only [crossEdges, Finset.mul_sum]
      _ ≤ ∑ _y ∈ I, P.card := Finset.sum_le_sum fun y _ => hPdeg y
      _ = d * p := by simp [d, p]
  let M_sum : ℕ := ∑ y ∈ I, (G.neighborFinset y).card
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsR : (0 : ℝ) < (u : ℝ) + (w : ℝ) := add_pos huR hwR
  have hcomb : (L : ℝ) * ((u : ℝ) + (w : ℝ)) * (d : ℝ) * (2 * (h : ℝ)) ^ 2 <
      25 * (2 * (d : ℝ) * ((u : ℝ) + (w : ℝ)) * (p : ℝ) ^ 2 +
        4 * (d : ℝ) * (p : ℝ) * ((w : ℝ) * (A.card : ℝ) + (u : ℝ) * (B.card : ℝ)) +
        2 * (L : ℝ) * (u : ℝ) * (w : ℝ) * ((M_sum : ℝ) + (d : ℝ) * (p : ℝ) / 2)) := by
    have hw_mul : (L : ℝ) * (w : ℝ) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) <
        (L : ℝ) * (w : ℝ) * (25 * ((d : ℝ) * ((inducedEdges2 G P + 2 * crossEdges G P A : ℕ) : ℝ) +
          2 * (u : ℝ) * ((crossEdges G I P + crossEdges G I A : ℕ) : ℝ))) :=
      mul_lt_mul_of_pos_left hA_mix (mul_pos hLR hwR)
    have hu_mul : (L : ℝ) * (u : ℝ) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) <
        (L : ℝ) * (u : ℝ) * (25 * ((d : ℝ) * ((inducedEdges2 G P + 2 * crossEdges G P B : ℕ) : ℝ) +
          2 * (w : ℝ) * ((crossEdges G I P + crossEdges G I B : ℕ) : ℝ))) :=
      mul_lt_mul_of_pos_left hB_mix (mul_pos hLR huR)
    have hPP_R : (L : ℝ) * (inducedEdges2 G P : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by exact_mod_cast hPP
    have hPA_R : (L : ℝ) * (crossEdges G P A : ℝ) ≤ 2 * (p : ℝ) * (A.card : ℝ) := by exact_mod_cast hPA_e
    have hPB_R : (L : ℝ) * (crossEdges G P B : ℝ) ≤ 2 * (p : ℝ) * (B.card : ℝ) := by exact_mod_cast hPB_e
    have hIP_R : 2 * (crossEdges G I P : ℝ) ≤ (d : ℝ) * (p : ℝ) := by exact_mod_cast hIP_le
    have hMsum_R : (crossEdges G I P : ℝ) + (crossEdges G I A : ℝ) + (crossEdges G I B : ℝ) = (M_sum : ℝ) := by
      exact_mod_cast hMsum_eq
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hsum_lt : (L : ℝ) * ((u : ℝ) + (w : ℝ)) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) <
        25 * ((d : ℝ) * ((u : ℝ) + (w : ℝ)) * ((L : ℝ) * (inducedEdges2 G P : ℝ)) +
          2 * (d : ℝ) * (w : ℝ) * ((L : ℝ) * (crossEdges G P A : ℝ)) +
          2 * (d : ℝ) * (u : ℝ) * ((L : ℝ) * (crossEdges G P B : ℝ)) +
          2 * (L : ℝ) * (u : ℝ) * (w : ℝ) *
            ((2 * (crossEdges G I P : ℝ) + (crossEdges G I A : ℝ) + (crossEdges G I B : ℝ)))) := by
      have hadd := add_lt_add hw_mul hu_mul
      push_cast at hadd
      have hlhs_eq : (L : ℝ) * ((u : ℝ) + (w : ℝ)) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) =
          (L : ℝ) * (w : ℝ) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) +
            (L : ℝ) * (u : ℝ) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) := by ring
      have hrhs_eq : 25 * ((d : ℝ) * ((u : ℝ) + (w : ℝ)) * ((L : ℝ) * (inducedEdges2 G P : ℝ)) +
            2 * (d : ℝ) * (w : ℝ) * ((L : ℝ) * (crossEdges G P A : ℝ)) +
            2 * (d : ℝ) * (u : ℝ) * ((L : ℝ) * (crossEdges G P B : ℝ)) +
            2 * (L : ℝ) * (u : ℝ) * (w : ℝ) *
              (2 * (crossEdges G I P : ℝ) + (crossEdges G I A : ℝ) + (crossEdges G I B : ℝ))) =
          (L : ℝ) * (w : ℝ) * (25 * ((d : ℝ) * ((inducedEdges2 G P : ℝ) + 2 * (crossEdges G P A : ℝ)) +
            2 * (u : ℝ) * ((crossEdges G I P : ℝ) + (crossEdges G I A : ℝ)))) +
          (L : ℝ) * (u : ℝ) * (25 * ((d : ℝ) * ((inducedEdges2 G P : ℝ) + 2 * (crossEdges G P B : ℝ)) +
            2 * (w : ℝ) * ((crossEdges G I P : ℝ) + (crossEdges G I B : ℝ)))) := by ring
      rw [hlhs_eq, hrhs_eq]; exact hadd
    have hb1 : (d : ℝ) * ((u : ℝ) + (w : ℝ)) * ((L : ℝ) * (inducedEdges2 G P : ℝ)) ≤
        (d : ℝ) * ((u : ℝ) + (w : ℝ)) * (2 * (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hPP_R (mul_nonneg hd_nn (le_of_lt hsR))
    have hb2 : 2 * (d : ℝ) * (w : ℝ) * ((L : ℝ) * (crossEdges G P A : ℝ)) ≤
        2 * (d : ℝ) * (w : ℝ) * (2 * (p : ℝ) * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hPA_R (mul_nonneg (mul_nonneg (by positivity) hd_nn) (le_of_lt hwR))
    have hb3 : 2 * (d : ℝ) * (u : ℝ) * ((L : ℝ) * (crossEdges G P B : ℝ)) ≤
        2 * (d : ℝ) * (u : ℝ) * (2 * (p : ℝ) * (B.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hPB_R (mul_nonneg (mul_nonneg (by positivity) hd_nn) (le_of_lt huR))
    have hb4 : 2 * (L : ℝ) * (u : ℝ) * (w : ℝ) *
          (2 * (crossEdges G I P : ℝ) + (crossEdges G I A : ℝ) + (crossEdges G I B : ℝ)) ≤
        2 * (L : ℝ) * (u : ℝ) * (w : ℝ) * ((M_sum : ℝ) + (d : ℝ) * (p : ℝ) / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_of_lt hLR)) (le_of_lt huR)) (le_of_lt hwR))
      linarith only [hMsum_R, hIP_R]
    have hcomb_eq : (L : ℝ) * ((u : ℝ) + (w : ℝ)) * (d : ℝ) * (2 * (h : ℝ)) ^ 2 =
        (L : ℝ) * ((u : ℝ) + (w : ℝ)) * ((2 * (h : ℝ)) ^ 2 * (d : ℝ)) := by ring
    have hrhs_eq2 : 25 * (2 * (d : ℝ) * ((u : ℝ) + (w : ℝ)) * (p : ℝ) ^ 2 +
          4 * (d : ℝ) * (p : ℝ) * ((w : ℝ) * (A.card : ℝ) + (u : ℝ) * (B.card : ℝ)) +
          2 * (L : ℝ) * (u : ℝ) * (w : ℝ) * ((M_sum : ℝ) + (d : ℝ) * (p : ℝ) / 2)) =
        25 * ((d : ℝ) * ((u : ℝ) + (w : ℝ)) * (2 * (p : ℝ) ^ 2) +
          2 * (d : ℝ) * (w : ℝ) * (2 * (p : ℝ) * (A.card : ℝ)) +
          2 * (d : ℝ) * (u : ℝ) * (2 * (p : ℝ) * (B.card : ℝ)) +
          2 * (L : ℝ) * (u : ℝ) * (w : ℝ) * ((M_sum : ℝ) + (d : ℝ) * (p : ℝ) / 2)) := by ring
    rw [hcomb_eq, hrhs_eq2]
    linarith only [hsum_lt, hb1, hb2, hb3, hb4]
  -- Compare with target normalized bound via exact algebraic identity on `(u - w)^2`
  have ha_eq : (A.card : ℝ) = (h : ℝ) - (p : ℝ) - (u : ℝ) := by
    have : A.card + p + u = h := by omega
    linarith [show (A.card : ℝ) + (p : ℝ) + (u : ℝ) = (h : ℝ) by exact_mod_cast this]
  have hb_eq : (B.card : ℝ) = (h : ℝ) - (p : ℝ) - (w : ℝ) := by
    have : B.card + p + w = h := by omega
    linarith [show (B.card : ℝ) + (p : ℝ) + (w : ℝ) = (h : ℝ) by exact_mod_cast this]
  have hsd_eq : (u : ℝ) + (w : ℝ) = (d : ℝ) - (p : ℝ) := by
    have : (u : ℝ) + (w : ℝ) + (p : ℝ) = (d : ℝ) := by exact_mod_cast huw_sum
    linarith only [this]
  have hL13_R : (13 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL13
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp_nnR : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hM_nnR : (0 : ℝ) ≤ (M_sum : ℝ) := Nat.cast_nonneg M_sum
  have h_diff_nn : 0 ≤ ((u : ℝ) - (w : ℝ)) ^ 2 *
      (((L : ℝ) / 2) * (M_sum : ℝ) + ((L : ℝ) / 4 - 2) * (d : ℝ) * (p : ℝ)) := by
    refine mul_nonneg (sq_nonneg _) ?_
    have h1 : 0 ≤ ((L : ℝ) / 2) * (M_sum : ℝ) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg L) (by norm_num)) hM_nnR
    have h2 : 0 ≤ ((L : ℝ) / 4 - 2) * (d : ℝ) * (p : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith only [hL13_R]) (le_of_lt hd_posR)) hp_nnR
    linarith only [h1, h2]
  have hpoly : (L : ℝ) * ((d : ℝ) - (p : ℝ)) * (d : ℝ) * (2 * (h : ℝ)) ^ 2 <
      50 * ((p : ℝ) * (2 * (h : ℝ) - (d : ℝ)) * ((d : ℝ) - (p : ℝ)) * (d : ℝ) +
        (L : ℝ) * ((d : ℝ) - (p : ℝ)) ^ 2 * (M_sum : ℝ) / 4 +
        (L : ℝ) * ((d : ℝ) - (p : ℝ)) ^ 2 * (d : ℝ) * (p : ℝ) / 8) := by
    rw [ha_eq, hb_eq] at hcomb
    rw [← hsd_eq]
    have hd_sub : (d : ℝ) = (u : ℝ) + (w : ℝ) + (p : ℝ) := by linarith only [hsd_eq]
    have h_id : 50 * ((p : ℝ) * (2 * (h : ℝ) - (d : ℝ)) * ((u : ℝ) + (w : ℝ)) * (d : ℝ) +
        (L : ℝ) * ((u : ℝ) + (w : ℝ)) ^ 2 * (M_sum : ℝ) / 4 +
        (L : ℝ) * ((u : ℝ) + (w : ℝ)) ^ 2 * (d : ℝ) * (p : ℝ) / 8) -
        25 * (2 * (d : ℝ) * ((u : ℝ) + (w : ℝ)) * (p : ℝ) ^ 2 +
          4 * (d : ℝ) * (p : ℝ) * ((w : ℝ) * ((h : ℝ) - (p : ℝ) - (u : ℝ)) +
            (u : ℝ) * ((h : ℝ) - (p : ℝ) - (w : ℝ))) +
          2 * (L : ℝ) * (u : ℝ) * (w : ℝ) * ((M_sum : ℝ) + (d : ℝ) * (p : ℝ) / 2)) =
        25 * (((u : ℝ) - (w : ℝ)) ^ 2 *
          (((L : ℝ) / 2) * (M_sum : ℝ) + ((L : ℝ) / 4 - 2) * (d : ℝ) * (p : ℝ))) := by
      rw [hd_sub]; ring
    linarith only [hcomb, h_diff_nn, h_id]
  refine ⟨p, hLP, hp_lt_d, ?_⟩
  have hn_eq : (Fintype.card V : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hnh
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    rw [hn_eq]; exact_mod_cast (by omega : 0 < 2 * h)
  have hs_posR : (0 : ℝ) < (d : ℝ) - (p : ℝ) := by linarith only [hsR, hsd_eq]
  exact core_real_finish (L : ℝ) (h : ℝ) (p : ℝ) (d : ℝ) (M_sum : ℝ) (Fintype.card V : ℝ)
    hn_eq hn_pos hLR hd_posR hs_posR hpoly

/-- **Full Branch Closure (`oddGirth(G - N(v)) ≥ 15`, `astra-07` Pass 68):**
Under `htf`, `heven`, `5α < 2n`, `50 * e(G[S]) > n²` for halves, and `¬ G.Colorable 3`,
NO minimum-degree vertex `v` can have `oddGirth(G - N(v)) ≥ 15`. -/
theorem odd_girth_15_refutes (htf : G.CliqueFree 3) (heven : Even (Fintype.card V))
    (hindep : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 2 * Fintype.card V)
    (hbad : ∀ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V →
      50 * (G.induce (S : Set V)).edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3) (v : V)
    (hmin_deg : ∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card)
    (hgirth : ∀ m : ℕ, ∀ c : Fin m → V,
      IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → 15 ≤ m) :
    False := by
  have hnot2 : ¬ (G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).Colorable 2 :=
    not_colorable2_sdiff_neighborFinset G htf hnot3 v
  have hdeg20 : 20 * (G.neighborFinset v).card ≤ 4 * Fintype.card V :=
    odd_girth_min_deg_bound G htf 15 (by decide) v hmin_deg hnot2 hgirth
  obtain ⟨p, hp15, hp_lt_d, hcore⟩ :=
    odd_girth_core_ineq G htf heven hindep hbad hnot3 v 15 (by decide) hgirth
  dsimp only at hcore
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < (G.neighborFinset v).card := by omega
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this (Finset.card_le_univ _))
  have hd_pos : (0 : ℝ) < ((G.neighborFinset v).card : ℝ) := by exact_mod_cast (by omega : 0 < (G.neighborFinset v).card)
  have hD_le : ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) ≤ 1 / 5 := by
    rw [div_le_iff₀ hn_pos]
    have : ((20 * (G.neighborFinset v).card : ℕ) : ℝ) ≤ ((4 * Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast hdeg20
    push_cast at this; linarith
  have hr_nn : (0 : ℝ) ≤ (p : ℝ) / (Fintype.card V : ℝ) := by positivity
  have hr_lt_D : (p : ℝ) / (Fintype.card V : ℝ) ≤ ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hp_lt_d) (le_of_lt hn_pos)
  have hM_le : ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) /
      (((G.neighborFinset v).card : ℝ) * (Fintype.card V : ℝ)) ≤ 2 / 5 := by
    rw [div_le_iff₀ (mul_pos hd_pos hn_pos)]
    have hsum : 5 * ∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card ≤
        (G.neighborFinset v).card * (2 * Fintype.card V) := by
      rw [Finset.mul_sum]
      calc ∑ y ∈ G.neighborFinset v, 5 * (G.neighborFinset y).card
          ≤ ∑ _y ∈ G.neighborFinset v, 2 * Fintype.card V :=
              Finset.sum_le_sum fun y _ => Nat.le_of_lt (hindep _ (isIndepSet_neighborFinset G htf y))
        _ = (G.neighborFinset v).card * (2 * Fintype.card V) := by simp
    have hsumR : (5 : ℝ) * ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) ≤
        ((G.neighborFinset v).card : ℝ) * (2 * (Fintype.card V : ℝ)) := by exact_mod_cast hsum
    linarith
  have hstep : ((p : ℝ) / (Fintype.card V : ℝ)) * (1 - ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ)) / 15 +
      (((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) - (p : ℝ) / (Fintype.card V : ℝ)) *
        (((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) /
          (((G.neighborFinset v).card : ℝ) * (Fintype.card V : ℝ)) +
          (p : ℝ) / (Fintype.card V : ℝ) / 2) / 4 ≤
      ((p : ℝ) / (Fintype.card V : ℝ)) * (1 - ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ)) / 15 +
      (((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) - (p : ℝ) / (Fintype.card V : ℝ)) *
        (2 / 5 + (p : ℝ) / (Fintype.card V : ℝ) / 2) / 4 := by
    have hDr : 0 ≤ ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) - (p : ℝ) / (Fintype.card V : ℝ) := by
      linarith
    nlinarith
  have hbud := neither_budget_15 ((G.neighborFinset v).card / (Fintype.card V : ℝ))
    ((p : ℝ) / (Fintype.card V : ℝ)) hD_le hr_nn
  linarith

/-- **Direct `R4.H2` Branch Closure Corollary (`oddGirth(G - N(v)) ≥ 15`):**
Closes ALL graphs in `OMA.R_Erdos128_erdos_128_R4_H2_R1.H2` having a minimum-degree
vertex `v` whose uncovered set `univ \ N(v)` has odd girth at least `15`. -/
theorem odd_girth_15_closes_R4H2_H2 (htf : G.CliqueFree 3) (heven : Even (Fintype.card V))
    (hindep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hbad : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3)
    (hmin15 : ∃ v : V, (∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card) ∧
      (∀ m : ℕ, ∀ c : Fin m → V, IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → 15 ≤ m)) :
    False := by
  obtain ⟨v, hmin_deg, hgirth⟩ := hmin15
  refine odd_girth_15_refutes G htf heven (fun I hI => ?_) (fun S hS => ?_) hnot3 v hmin_deg hgirth
  · simpa only [Set.ncard_coe_finset] using hindep (I : Set V) hI
  · simpa only [Set.ncard_coe_finset] using hbad (S : Set V) (by simpa only [Set.ncard_coe_finset])

/-- **Pass 69 Quantitative Restrictions at Odd Girth `13` (`astra-07` Pass 69):**
Under `htf`, `heven`, `5α < 2n`, `50 * e(G[S]) > n²` for halves, and `¬ G.Colorable 3`,
for any minimum-degree `v` with `oddGirth(G - N(v)) ≥ 13`, we get `p = |P| ≥ 13` and all four
strict/sharp Pass 69 bounds:
  1. `9 * d ≤ 2 * n` (`D ≤ 2/9`)
  2. `260 * d > 52 * n + 35 * p` (`D > 1/5 + 7 * r / 52`)
  3. `10 * p < n` (`r < 1/10`)
  4. `9 * n * d < 25 * ∑ y ∈ N(v), d(y)` (`M > 9/25`). -/
theorem odd_girth_13_forces_bounds (htf : G.CliqueFree 3) (heven : Even (Fintype.card V))
    (hindep : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 2 * Fintype.card V)
    (hbad : ∀ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V →
      50 * (G.induce (S : Set V)).edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3) (v : V)
    (hmin_deg : ∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card)
    (hgirth : ∀ m : ℕ, ∀ c : Fin m → V,
      IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → 13 ≤ m) :
    ∃ p : ℕ, 13 ≤ p ∧
      9 * (G.neighborFinset v).card ≤ 2 * Fintype.card V ∧
      52 * Fintype.card V + 35 * p < 260 * (G.neighborFinset v).card ∧
      10 * p < Fintype.card V ∧
      9 * Fintype.card V * (G.neighborFinset v).card <
        25 * ∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card := by
  have hnot2 : ¬ (G.induce ((Finset.univ \ G.neighborFinset v : Finset V) : Set V)).Colorable 2 :=
    not_colorable2_sdiff_neighborFinset G htf hnot3 v
  have hdeg18 : 18 * (G.neighborFinset v).card ≤ 4 * Fintype.card V :=
    odd_girth_min_deg_bound G htf 13 (by decide) v hmin_deg hnot2 hgirth
  have h92 : 9 * (G.neighborFinset v).card ≤ 2 * Fintype.card V := by omega
  obtain ⟨p, hp13, hp_lt_d, hcore⟩ :=
    odd_girth_core_ineq G htf heven hindep hbad hnot3 v 13 (by decide) hgirth
  dsimp only at hcore
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < (G.neighborFinset v).card := by omega
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this (Finset.card_le_univ _))
  have hd_pos : (0 : ℝ) < ((G.neighborFinset v).card : ℝ) := by exact_mod_cast (by omega : 0 < (G.neighborFinset v).card)
  have hD_le : ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) ≤ 2 / 9 := by
    rw [div_le_iff₀ hn_pos]
    have : ((9 * (G.neighborFinset v).card : ℕ) : ℝ) ≤ ((2 * Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast h92
    push_cast at this; linarith
  have hr_nn : (0 : ℝ) ≤ (p : ℝ) / (Fintype.card V : ℝ) := by positivity
  have hDr : 0 ≤ ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) - (p : ℝ) / (Fintype.card V : ℝ) := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hp_lt_d) (le_of_lt hn_pos))
  have hM_le_25 : ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) /
      (((G.neighborFinset v).card : ℝ) * (Fintype.card V : ℝ)) ≤ 2 / 5 := by
    rw [div_le_iff₀ (mul_pos hd_pos hn_pos)]
    have hsum : 5 * ∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card ≤
        (G.neighborFinset v).card * (2 * Fintype.card V) := by
      rw [Finset.mul_sum]
      calc ∑ y ∈ G.neighborFinset v, 5 * (G.neighborFinset y).card
          ≤ ∑ _y ∈ G.neighborFinset v, 2 * Fintype.card V :=
              Finset.sum_le_sum fun y _ => Nat.le_of_lt (hindep _ (isIndepSet_neighborFinset G htf y))
        _ = (G.neighborFinset v).card * (2 * Fintype.card V) := by simp
    have hsumR : (5 : ℝ) * ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) ≤
        ((G.neighborFinset v).card : ℝ) * (2 * (Fintype.card V : ℝ)) := by exact_mod_cast hsum
    linarith
  have hcost_25 : (1 / 50 : ℝ) <
      cost13 (((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ))
        ((p : ℝ) / (Fintype.card V : ℝ)) (2 / 5) := by
    unfold cost13
    nlinarith
  have hsl : 52 * Fintype.card V + 35 * p < 260 * (G.neighborFinset v).card := by
    by_contra hle
    have hleR : ((260 * (G.neighborFinset v).card : ℕ) : ℝ) ≤ ((52 * Fintype.card V + 35 * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_not_lt hle
    have hD_sl : ((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ) ≤
        1 / 5 + 7 * ((p : ℝ) / (Fintype.card V : ℝ)) / 52 := by
      rw [div_le_iff₀ hn_pos]
      push_cast at hleR
      have : (1 / 5 + 7 * ((p : ℝ) / (Fintype.card V : ℝ)) / 52) * (Fintype.card V : ℝ) =
          (52 * (Fintype.card V : ℝ) + 35 * (p : ℝ)) / 260 := by field_simp; ring
      linarith
    have hbud := slope_budget_13 ((G.neighborFinset v).card / (Fintype.card V : ℝ))
      ((p : ℝ) / (Fintype.card V : ℝ)) hr_nn hD_sl
    linarith
  have hsp : 10 * p < Fintype.card V := by
    by_contra hle
    have hleR : (Fintype.card V : ℝ) ≤ 10 * (p : ℝ) := by exact_mod_cast Nat.le_of_not_lt hle
    have hr_ge : (1 / 10 : ℝ) ≤ (p : ℝ) / (Fintype.card V : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have hbud := smallPacking_budget_13 ((G.neighborFinset v).card / (Fintype.card V : ℝ))
      ((p : ℝ) / (Fintype.card V : ℝ)) hD_le hr_ge
    linarith
  have hmean : 9 * Fintype.card V * (G.neighborFinset v).card <
      25 * ∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card := by
    by_contra hle
    have hleR : 25 * ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) ≤
        9 * (Fintype.card V : ℝ) * ((G.neighborFinset v).card : ℝ) := by
      exact_mod_cast Nat.le_of_not_lt hle
    have hM_le_925 : ((∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card : ℕ) : ℝ) /
        (((G.neighborFinset v).card : ℝ) * (Fintype.card V : ℝ)) ≤ 9 / 25 := by
      rw [div_le_iff₀ (mul_pos hd_pos hn_pos)]; linarith
    have hcost_925 : (1 / 50 : ℝ) <
        cost13 (((G.neighborFinset v).card : ℝ) / (Fintype.card V : ℝ))
          ((p : ℝ) / (Fintype.card V : ℝ)) (9 / 25) := by
      unfold cost13
      nlinarith
    have hbud := neighborMean_budget_13 ((G.neighborFinset v).card / (Fintype.card V : ℝ))
      ((p : ℝ) / (Fintype.card V : ℝ)) hD_le hr_nn
    linarith
  exact ⟨p, hp13, h92, hsl, hsp, hmean⟩

/-- **Minimum-Degree `δ ≤ n / 5` Odd-Girth `≤ 11` Corollary:**
If `5 * deg(v) ≤ |V|` at a minimum-degree vertex `v`, then `univ \ N(v)` must contain
an odd cycle of length at most `11`. -/
theorem odd_girth_13_refutes_delta_le_n5 (htf : G.CliqueFree 3) (heven : Even (Fintype.card V))
    (hindep : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 2 * Fintype.card V)
    (hbad : ∀ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V →
      50 * (G.induce (S : Set V)).edgeSet.ncard > Fintype.card V ^ 2)
    (hnot3 : ¬ G.Colorable 3) (v : V)
    (hmin_deg : ∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card)
    (hd5 : 5 * (G.neighborFinset v).card ≤ Fintype.card V)
    (hgirth : ∀ m : ℕ, ∀ c : Fin m → V,
      IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → 13 ≤ m) :
    False := by
  obtain ⟨p, hp13, _, hsl, _, _⟩ :=
    odd_girth_13_forces_bounds G htf heven hindep hbad hnot3 v hmin_deg hgirth
  omega

end CyclePackingAndExclusion

end H2OddCyclePackingExclusion

namespace OMA.R_Erdos128_erdos_128_R4_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.Colorable 3 →
    (∀ v : V, (∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card) →
      (∃ m : ℕ, m ≤ 11 ∧ ∃ c : Fin m → V,
        Odd m ∧ 3 ≤ m ∧ (∀ i : Fin m, c i ∈ Finset.univ \ G.neighborFinset v) ∧
        Function.Injective c ∧
        ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) →
      False)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.Colorable 3 →
    (∀ v : V, (∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card) →
      Fintype.card V < 5 * (G.neighborFinset v).card →
      (∀ m : ℕ, ∀ c : Fin m → V,
        (Odd m ∧ 3 ≤ m ∧ (∀ i : Fin m, c i ∈ Finset.univ \ G.neighborFinset v) ∧
        Function.Injective c ∧
        ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) → 13 ≤ m) →
      False)

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4_H2_R1.H2 := by
  intro h1 h2 V _ G hTF hEven hInd hDiam hAlpha hExp hDeg hBad hNot3 _ _ _
  obtain ⟨v0, hv0⟩ := hDeg
  have hDeg' : ∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V := ⟨v0, hv0⟩
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v0, Finset.mem_univ v0⟩
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (Finset.univ : Finset V) (fun x => (G.neighborFinset x).card) hne
  have hvmin' : ∀ y : V, (G.neighborFinset v).card ≤ (G.neighborFinset y).card :=
    fun y => hvmin y (Finset.mem_univ y)
  by_cases h11 : ∃ m : ℕ, m ≤ 11 ∧ ∃ c : Fin m → V,
      Odd m ∧ 3 ≤ m ∧ (∀ i : Fin m, c i ∈ Finset.univ \ G.neighborFinset v) ∧
      Function.Injective c ∧
      ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  · exact h1 V G hTF hEven hInd hDiam hAlpha hExp hDeg' hBad hNot3 v hvmin' h11
  · have hgirth : ∀ m : ℕ, ∀ c : Fin m → V,
        H2OddCyclePackingExclusion.IsOddCycleIn G (Finset.univ \ G.neighborFinset v) m c → 13 ≤ m := by
      intro m c hc
      have hm12 : 12 ≤ m := by
        by_contra hlt
        exact h11 ⟨m, by omega, c, hc.odd_len, hc.len_ge3, hc.mem_R, hc.inj, hc.adj_next⟩
      rcases Nat.even_or_odd m with hev | ⟨k, rfl⟩
      · exact False.elim ((Nat.not_even_iff_odd.mpr hc.odd_len) hev)
      · omega
    by_cases hd5 : 5 * (G.neighborFinset v).card ≤ Fintype.card V
    · have hindep' : ∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card < 2 * Fintype.card V := by
        intro I hI
        simpa [Set.ncard_coe_finset] using hAlpha (I : Set V) hI
      have hbad' : ∀ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V →
          50 * (G.induce (S : Set V)).edgeSet.ncard > Fintype.card V ^ 2 := by
        intro S hS
        apply hBad (S : Set V)
        simpa [Set.ncard_coe_finset] using hS
      exact H2OddCyclePackingExclusion.odd_girth_13_refutes_delta_le_n5 G hTF hEven hindep' hbad' hNot3 v hvmin' hd5 hgirth
    · exact h2 V G hTF hEven hInd hDiam hAlpha hExp hDeg' hBad hNot3 v hvmin' (by omega) (fun m c hc => hgirth m c ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2⟩)

end OMA.R_Erdos128_erdos_128_R4_H2_R1_H2_R1
