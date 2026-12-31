import OMAReductions.R_opg_4_flow_conjecture_R1
import Mathlib

/-!
Tutte's `4`-flow conjecture for `10 ≤ |V|`: Eulerian `2`-flows, parallel-bundle `3`-flows, and `4`-EC split.

-- Credit: @pyaf

Proves `OMA.R_opg_4_flow_conjecture_R1.H2` unconditionally for:
1. all Eulerian (even-degree) multigraphs on `10 ≤ |V|` (establishing a nowhere-zero `2`-flow, hence `4`-flow,
   by maximal-trail circuit decomposition), and
2. all multigraphs on `10 ≤ |V|` where every non-loop edge has a parallel companion (establishing a
   nowhere-zero `3`-flow, hence `4`-flow),
and splits remaining Petersen-minor-free bridgeless multigraphs into the `4`-edge-connected case
(`H1`, Jaeger's `4`-flow theorem) and `2, 3`-edge-cut graphs (`H2`).
-/

namespace OMA.R_opg_4_flow_conjecture_R1_H2_R1

open OMA.S_opg_4_flow_conjecture

private lemma sum_alt_even (m : ℕ) :
    (∑ i : Fin (2 * m), (if i.val % 2 = 0 then (1 : ℤ) else -1)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_pos h0, if_neg h1, ih]
    norm_num

private lemma zero_sum_fin_ne1 (N : ℕ) (hN : N ≠ 1) :
    ∃ g : Fin N → ℤ, (∀ i, 0 < |g i| ∧ |g i| < 4) ∧ (∑ i : Fin N, g i) = 0 := by
  by_cases h0 : N = 0
  · subst h0
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  · by_cases heven : N % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
      subst hm
      refine ⟨fun i => if i.val % 2 = 0 then 1 else -1, ?_, sum_alt_even m⟩
      intro i
      by_cases h : i.val % 2 = 0 <;> simp [h]
    · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 3 := ⟨(N - 3) / 2, by omega⟩
      subst hm
      let g : Fin (2 * m + 3) → ℤ := fun i =>
        if i.val = 0 then 2
        else if i.val = 1 then -1
        else if i.val = 2 then -1
        else if (i.val - 3) % 2 = 0 then 1 else -1
      refine ⟨g, ?_, ?_⟩
      · intro i
        dsimp only [g]
        split_ifs <;> norm_num
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h1 : (Fin.succ (0 : Fin (2 * m + 2)) : Fin (2 * m + 3)) = ⟨1, by omega⟩ := rfl
        have h2 : (Fin.succ (Fin.succ (0 : Fin (2 * m + 1))) : Fin (2 * m + 3)) = ⟨2, by omega⟩ := rfl
        have h3 : ∀ j : Fin (2 * m), (j.succ.succ.succ : Fin (2 * m + 3)) = ⟨j.val + 3, by omega⟩ :=
          fun j => Fin.ext (by simp)
        simp only [h1, h2, h3]
        have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
        have hg1 : g ⟨1, by omega⟩ = -1 := by dsimp only [g]; norm_num
        have hg2 : g ⟨2, by omega⟩ = -1 := by dsimp only [g]; norm_num
        have hrest : (∑ j : Fin (2 * m), g ⟨j.val + 3, by omega⟩) =
            ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g]
          have hj0 : j.val + 3 ≠ 0 := by omega
          have hj1 : j.val + 3 ≠ 1 := by omega
          have hj2 : j.val + 3 ≠ 2 := by omega
          rw [if_neg hj0, if_neg hj1, if_neg hj2]
          simp only [Nat.add_sub_cancel]
        rw [hg0, hg1, hg2, hrest, sum_alt_even m]
        norm_num

private lemma bundle_zero_flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) {u w : V} (huw : u ≠ w) (B : Finset E)
    (hB : ∀ e ∈ B, (tail e = u ∧ head e = w) ∨ (tail e = w ∧ head e = u))
    (hcard : B.card ≠ 1) :
    ∃ fB : E → ℤ,
      (∀ e ∉ B, fB e = 0) ∧
      (∀ e ∈ B, 0 < |fB e| ∧ |fB e| < 4) ∧
      (∀ v : V, (∑ e : E, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) = 0) := by
  classical
  rcases zero_sum_fin_ne1 B.card hcard with ⟨g_fin, hg_bd, hg_sum⟩
  let eB : B ≃ Fin B.card := (Fintype.equivFin B).trans (Fin.castOrderIso (Fintype.card_coe B)).toEquiv
  let sgn : E → ℤ := fun e => if head e = w then 1 else -1
  let fB : E → ℤ := fun e => if he : e ∈ B then sgn e * g_fin (eB ⟨e, he⟩) else 0
  have hsum_B : (∑ e ∈ B, sgn e * fB e) = 0 := by
    calc (∑ e ∈ B, sgn e * fB e)
        = ∑ e : B, sgn e.1 * fB e.1 := (Finset.sum_coe_sort B (fun e => sgn e * fB e)).symm
      _ = ∑ e : B, g_fin (eB e) := by
          refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
          dsimp only [fB]
          rw [dif_pos he]
          dsimp only [sgn]
          split_ifs <;> ring
      _ = ∑ i : Fin B.card, g_fin i := Fintype.sum_equiv eB _ g_fin (fun _ => rfl)
      _ = 0 := hg_sum
  refine ⟨fB, ?_, ?_, ?_⟩
  · intro e he
    dsimp only [fB]
    exact dif_neg he
  · intro e he
    dsimp only [fB]
    rw [dif_pos he]
    have hbd := hg_bd (eB ⟨e, he⟩)
    dsimp only [sgn]
    by_cases hh : head e = w
    · rw [if_pos hh, one_mul]; exact hbd
    · rw [if_neg hh, neg_one_mul, abs_neg]; exact hbd
  · intro v
    have hsplit : (∑ e : E, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) =
        (∑ e ∈ Finset.univ \ B, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) +
        (∑ e ∈ B, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) :=
      (Finset.sum_sdiff (Finset.subset_univ B)).symm
    have hout : (∑ e ∈ Finset.univ \ B,
        ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hnot : e ∉ B := (Finset.mem_sdiff.mp he).2
      have hf0 : fB e = 0 := by dsimp only [fB]; exact dif_neg hnot
      rw [hf0]
      simp
    rw [hsplit, hout, zero_add]
    by_cases hvw : v = w
    · rw [hvw]
      have hin : (∑ e ∈ B, ((if head e = w then fB e else 0) - (if tail e = w then fB e else 0))) =
          ∑ e ∈ B, sgn e * fB e := by
        refine Finset.sum_congr rfl fun e he => ?_
        dsimp only [sgn]
        rcases hB e he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
        · rw [ht_eq, hh_eq, if_pos rfl, if_neg huw, if_pos rfl]; ring
        · rw [ht_eq, hh_eq, if_neg huw, if_pos rfl, if_neg huw]; ring
      rw [hin, hsum_B]
    · by_cases hvu : v = u
      · rw [hvu]
        have hin : (∑ e ∈ B, ((if head e = u then fB e else 0) - (if tail e = u then fB e else 0))) =
            - ∑ e ∈ B, sgn e * fB e := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e he => ?_
          dsimp only [sgn]
          rcases hB e he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
          · rw [ht_eq, hh_eq, if_neg huw.symm, if_pos rfl, if_pos rfl]; ring
          · rw [ht_eq, hh_eq, if_pos rfl, if_neg huw.symm, if_neg huw]; ring
        rw [hin, hsum_B, neg_zero]
      · refine Finset.sum_eq_zero fun e he => ?_
        rcases hB e he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
        · rw [ht_eq, hh_eq, if_neg (Ne.symm hvw), if_neg (Ne.symm hvu)]; ring
        · rw [ht_eq, hh_eq, if_neg (Ne.symm hvu), if_neg (Ne.symm hvw)]; ring

private lemma net_flow_add {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g₁ g₂ : E → ℤ) (v : V) :
    (∑ e : E, ((if head e = v then g₁ e + g₂ e else 0) -
        (if tail e = v then g₁ e + g₂ e else 0))) =
      (∑ e : E, ((if head e = v then g₁ e else 0) - (if tail e = v then g₁ e else 0))) +
      (∑ e : E, ((if head e = v then g₂ e else 0) - (if tail e = v then g₂ e else 0))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v
  · rw [if_pos hh, if_pos hh, if_pos hh]
    by_cases ht : tail e = v
    · rw [if_pos ht, if_pos ht, if_pos ht]; ring
    · rw [if_neg ht, if_neg ht, if_neg ht]; ring
  · rw [if_neg hh, if_neg hh, if_neg hh]
    by_cases ht : tail e = v
    · rw [if_pos ht, if_pos ht, if_pos ht]; ring
    · rw [if_neg ht, if_neg ht, if_neg ht]; ring

private lemma net_flow_finset_sum {V E ι : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset ι) (g : ι → E → ℤ) (v : V) :
    (∑ e : E, ((if head e = v then ∑ i ∈ S, g i e else 0) -
        (if tail e = v then ∑ i ∈ S, g i e else 0))) =
      ∑ i ∈ S, ∑ e : E, ((if head e = v then g i e else 0) -
        (if tail e = v then g i e else 0)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (∑ e : E, ((if head e = v then ∑ i ∈ insert a s, g i e else 0) -
          (if tail e = v then ∑ i ∈ insert a s, g i e else 0))) =
        ∑ e : E, ((if head e = v then g a e + ∑ i ∈ s, g i e else 0) -
          (if tail e = v then g a e + ∑ i ∈ s, g i e else 0)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_insert ha]
    rw [hcongr, net_flow_add, ih, Finset.sum_insert ha]

private lemma net_flow_loops {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (v : V) :
    (∑ e : E, ((if head e = v then (if tail e = head e then (1 : ℤ) else 0) else 0) -
        (if tail e = v then (if tail e = head e then (1 : ℤ) else 0) else 0))) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hth : tail e = head e
  · rw [if_pos hth, hth]
    simp
  · rw [if_neg hth]
    simp

private lemma flow_conservation_of_net_zero {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ)
    (hnet : ∀ v : V, (∑ e : E, ((if head e = v then f e else 0) -
        (if tail e = v then f e else 0))) = 0) :
    ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  intro v
  rw [← sub_eq_zero, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact hnet v

private lemma no_simple_edge_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hnosimp : ¬ ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  classical
  let m : ℕ := Fintype.card V
  let eV : V ≃ Fin m := Fintype.equivFin V
  let P : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  let B : Fin m × Fin m → Finset E := fun p =>
    Finset.univ.filter (fun e =>
      (tail e = eV.symm p.1 ∧ head e = eV.symm p.2) ∨
      (tail e = eV.symm p.2 ∧ head e = eV.symm p.1))
  have hp_ne : ∀ p : {p // p ∈ P}, eV.symm p.1.1 ≠ eV.symm p.1.2 := by
    intro p h
    have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
    exact ne_of_lt hlt (eV.symm.injective h)
  have hp_card : ∀ p : {p // p ∈ P}, (B p.1).card ≠ 1 := by
    intro p hc1
    rcases Finset.card_eq_one.mp hc1 with ⟨e₀, he₀_eq⟩
    have he₀_mem : e₀ ∈ B p.1 := he₀_eq ▸ Finset.mem_singleton_self e₀
    have hne₀ : tail e₀ ≠ head e₀ := by
      rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rw [ht, hh]; exact hp_ne p
      · rw [ht, hh]; exact (hp_ne p).symm
    apply hnosimp
    refine ⟨e₀, hne₀, fun e' he'_ne hpar => he'_ne ?_⟩
    have he'_mem : e' ∈ B p.1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e', ?_⟩
      rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨ht₀, hh₀⟩ | ⟨ht₀, hh₀⟩ <;>
        rcases hpar with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
      · exact Or.inl ⟨ht'.trans ht₀, hh'.trans hh₀⟩
      · exact Or.inr ⟨ht'.trans hh₀, hh'.trans ht₀⟩
      · exact Or.inr ⟨ht'.trans ht₀, hh'.trans hh₀⟩
      · exact Or.inl ⟨ht'.trans hh₀, hh'.trans ht₀⟩
    rw [he₀_eq] at he'_mem
    exact Finset.mem_singleton.mp he'_mem
  have hex : ∀ p : {p // p ∈ P}, ∃ fB : E → ℤ,
      (∀ e ∉ B p.1, fB e = 0) ∧
      (∀ e ∈ B p.1, 0 < |fB e| ∧ |fB e| < 4) ∧
      (∀ v : V, (∑ e : E, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) = 0) :=
    fun p => bundle_zero_flow tail head (hp_ne p) (B p.1)
      (fun e he => (Finset.mem_filter.mp he).2) (hp_card p)
  let fp : {p // p ∈ P} → E → ℤ := fun p => Classical.choose (hex p)
  have hfp := fun p => Classical.choose_spec (hex p)
  let lp : E → ℤ := fun e => if tail e = head e then 1 else 0
  let f : E → ℤ := fun e => lp e + ∑ p : {p // p ∈ P}, fp p e
  refine ⟨f, ?_, flow_conservation_of_net_zero tail head f ?_⟩
  · intro e
    by_cases hth : tail e = head e
    · have hsum0 : (∑ p : {p // p ∈ P}, fp p e) = 0 := by
        refine Finset.sum_eq_zero fun p _ => (hfp p).1 e ?_
        intro heB
        rcases (Finset.mem_filter.mp heB).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact hp_ne p (ht.symm.trans (hth.trans hh))
        · exact (hp_ne p).symm (ht.symm.trans (hth.trans hh))
      dsimp only [f, lp]
      rw [if_pos hth, hsum0]
      norm_num
    · have hij_ne : eV (tail e) ≠ eV (head e) := eV.injective.ne hth
      have hp₀_ex : ∃ p₀ : {p // p ∈ P}, e ∈ B p₀.1 ∧ ∀ q : {p // p ∈ P}, q ≠ p₀ → e ∉ B q.1 := by
        by_cases hij : eV (tail e) < eV (head e)
        · let p₀ : {p // p ∈ P} := ⟨(eV (tail e), eV (head e)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
          refine ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            Or.inl ⟨(eV.symm_apply_apply _).symm, (eV.symm_apply_apply _).symm⟩⟩, ?_⟩
          intro q hq heqB
          apply hq
          apply Subtype.ext
          have hqlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
          rcases (Finset.mem_filter.mp heqB).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have h1 : q.1.1 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.2 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact Prod.ext h1 h2
          · have h1 : q.1.2 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.1 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact False.elim (lt_asymm hij (h2 ▸ h1 ▸ hqlt))
        · have hji : eV (head e) < eV (tail e) := lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm
          let p₀ : {p // p ∈ P} := ⟨(eV (head e), eV (tail e)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩
          refine ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            Or.inr ⟨(eV.symm_apply_apply _).symm, (eV.symm_apply_apply _).symm⟩⟩, ?_⟩
          intro q hq heqB
          apply hq
          apply Subtype.ext
          have hqlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
          rcases (Finset.mem_filter.mp heqB).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have h1 : q.1.1 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.2 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact False.elim (lt_asymm hji (h1 ▸ h2 ▸ hqlt))
          · have h1 : q.1.2 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.1 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact Prod.ext h2 h1
      rcases hp₀_ex with ⟨p₀, hp₀_mem, hp₀_uniq⟩
      have hsum_eq : (∑ p : {p // p ∈ P}, fp p e) = fp p₀ e :=
        Finset.sum_eq_single p₀ (fun q _ hq => (hfp q).1 e (hp₀_uniq q hq))
          (fun habs => False.elim (habs (Finset.mem_univ p₀)))
      dsimp only [f, lp]
      rw [if_neg hth, zero_add, hsum_eq]
      exact (hfp p₀).2.1 e hp₀_mem
  · intro v
    dsimp only [f]
    rw [net_flow_add, net_flow_loops tail head v, zero_add, net_flow_finset_sum]
    exact Finset.sum_eq_zero fun p _ => (hfp p).2.2 v

private lemma sum_succ_sub_castSucc (k : ℕ) (a : Fin (k + 1) → ℤ) :
    (∑ i : Fin k, (a i.succ - a i.castSucc)) = a (Fin.last k) - a 0 := by
  induction k with
  | zero =>
    have h0 : (Fin.last 0 : Fin (0 + 1)) = 0 := Fin.ext rfl
    rw [h0]
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin k, a i.castSucc.succ - a i.castSucc.castSucc =
        (fun j : Fin (k + 1) => a j.castSucc) i.succ -
        (fun j : Fin (k + 1) => a j.castSucc) i.castSucc := by
      intro i
      have heq : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := Fin.ext (by simp)
      rw [heq]
    rw [Finset.sum_congr rfl fun i _ => hcs i, ih (fun j => a j.castSucc)]
    have hc0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := Fin.ext (by simp)
    have hl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
    rw [hc0, hl]
    ring

private lemma sum_castSucc_add_succ (k : ℕ) (b : Fin (k + 1) → ℕ) :
    (∑ i : Fin k, (b i.castSucc + b i.succ)) + b 0 + b (Fin.last k) =
      2 * ∑ j : Fin (k + 1), b j := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]
    have h0 : (Fin.last 0 : Fin (0 + 1)) = 0 := Fin.ext rfl
    rw [h0]
    simp
    omega
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hrhs : (∑ j : Fin (k + 2), b j) =
        (∑ j : Fin (k + 1), b j.castSucc) + b (Fin.last (k + 1)) := Fin.sum_univ_castSucc b
    have hcs : ∀ i : Fin k, b i.castSucc.castSucc + b i.castSucc.succ =
        b i.castSucc.castSucc + b i.succ.castSucc := by
      intro i
      have heq : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := Fin.ext (by simp)
      rw [heq]
    have hih : (∑ i : Fin k, (b i.castSucc.castSucc + b i.succ.castSucc)) +
        b (0 : Fin (k + 1)).castSucc + b (Fin.last k).castSucc =
        2 * ∑ j : Fin (k + 1), b j.castSucc := ih (fun j => b j.castSucc)
    have hc0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := Fin.ext (by simp)
    have hl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
    rw [Finset.sum_congr rfl fun i _ => hcs i, hrhs, hl]
    rw [hc0] at hih
    omega

private lemma eulerian_two_flow_on {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) :
    ∀ (n : ℕ) (S : Finset E),
      S.card = n →
      (∀ e ∈ S, tail e ≠ head e) →
      (∀ v : V, (S.filter (fun e => tail e = v ∨ head e = v)).card % 2 = 0) →
      ∃ g : E → ℤ,
        (∀ e ∉ S, g e = 0) ∧
        (∀ e ∈ S, |g e| = 1) ∧
        (∀ v : V, (∑ e : E, ((if head e = v then g e else 0) - (if tail e = v then g e else 0))) = 0) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard hS_noloop hS_even
    by_cases hS0 : S.card = 0
    · have hemp : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hemp
      refine ⟨fun _ => 0, fun _ _ => rfl, fun e he => False.elim (Finset.notMem_empty e he), ?_⟩
      intro v
      simp
    · rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨e₀, he₀⟩
      let HasTrail : ℕ → Prop := fun k =>
        1 ≤ k ∧ ∃ (p : Fin k → E) (x : Fin (k + 1) → V),
          Function.Injective p ∧
          (∀ i : Fin k, p i ∈ S) ∧
          (∀ i : Fin k, (tail (p i) = x i.castSucc ∧ head (p i) = x i.succ) ∨
            (head (p i) = x i.castSucc ∧ tail (p i) = x i.succ))
      have htrail1 : HasTrail 1 := by
        refine ⟨le_refl 1, fun _ => e₀, fun j => if j.val = 0 then tail e₀ else head e₀,
          fun i₁ i₂ _ => Subsingleton.elim i₁ i₂, fun _ => he₀, fun i => ?_⟩
        dsimp only
        have hi0 : i.castSucc.val = 0 := by
          simp only [Fin.val_castSucc]
          omega
        have hi1 : i.succ.val ≠ 0 := by
          simp only [Fin.val_succ]
          omega
        rw [if_pos hi0, if_neg hi1]
        exact Or.inl ⟨rfl, rfl⟩
      have htrail_le : ∀ k : ℕ, HasTrail k → k ≤ S.card := by
        rintro k ⟨_, p, _, hp_inj, hpS, _⟩
        have hsub : Finset.univ.image p ⊆ S := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          exact hpS i
        have hc : (Finset.univ.image p).card = k := by
          rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
        exact hc ▸ Finset.card_le_card hsub
      let Kset : Finset ℕ := (Finset.range (S.card + 1)).filter HasTrail
      have h1_mem : 1 ∈ Kset :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htrail1⟩
      let k : ℕ := Kset.max' ⟨1, h1_mem⟩
      have hk_mem : k ∈ Kset := Finset.max'_mem Kset ⟨1, h1_mem⟩
      have hk_trail : HasTrail k := (Finset.mem_filter.mp hk_mem).2
      have hk_max : ¬ HasTrail (k + 1) := by
        intro hsucc
        have hleS : k + 1 ≤ S.card := htrail_le (k + 1) hsucc
        have hmem_succ : k + 1 ∈ Kset :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
        have hle_k : k + 1 ≤ k := Finset.le_max' Kset (k + 1) hmem_succ
        omega
      rcases hk_trail with ⟨hk1, p, x, hp_inj, hpS, hpx⟩
      let T : Finset E := Finset.univ.image p
      have hT_sub : T ⊆ S := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact hpS i
      have hT_card : T.card = k := by
        dsimp only [T]
        rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
      have hT_inc_parity : ∀ v : V,
          (T.filter (fun e => tail e = v ∨ head e = v)).card +
            (if x 0 = v then 1 else 0) + (if x (Fin.last k) = v then 1 else 0) =
          2 * ∑ j : Fin (k + 1), (if x j = v then 1 else 0) := by
        intro v
        have hcard_eq : (T.filter (fun e => tail e = v ∨ head e = v)).card =
            ∑ i : Fin k, ((if x i.castSucc = v then 1 else 0) + (if x i.succ = v then 1 else 0)) := by
          rw [Finset.card_filter]
          dsimp only [T]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => hp_inj h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne_th : tail (p i) ≠ head (p i) := hS_noloop (p i) (hpS i)
          rcases hpx i with ⟨ht_eq, hh_eq⟩ | ⟨hh_eq, ht_eq⟩
          · have hcs_ne : x i.castSucc ≠ x i.succ := by rw [← ht_eq, ← hh_eq]; exact hne_th
            rw [ht_eq, hh_eq]
            by_cases h1 : x i.castSucc = v
            · rw [if_pos (Or.inl h1), if_pos h1, if_neg (fun h2 => hcs_ne (h1.trans h2.symm))]
            · by_cases h2 : x i.succ = v
              · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
              · rw [if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2]
          · have hcs_ne : x i.castSucc ≠ x i.succ := by rw [← hh_eq, ← ht_eq]; exact hne_th.symm
            rw [ht_eq, hh_eq]
            by_cases h1 : x i.castSucc = v
            · rw [if_pos (Or.inr h1), if_pos h1, if_neg (fun h2 => hcs_ne (h1.trans h2.symm))]
            · by_cases h2 : x i.succ = v
              · rw [if_pos (Or.inl h2), if_neg h1, if_pos h2]
              · rw [if_neg (fun h => h.elim h2 h1), if_neg h1, if_neg h2]
        rw [hcard_eq]
        exact sum_castSucc_add_succ k (fun j => if x j = v then 1 else 0)
      have hx_closed : x (Fin.last k) = x 0 := by
        by_contra hne_end
        let v_end : V := x (Fin.last k)
        have hpar_end := hT_inc_parity v_end
        have hx0_ne : x 0 ≠ v_end := Ne.symm hne_end
        have hxl_eq : x (Fin.last k) = v_end := rfl
        rw [if_neg hx0_ne, if_pos hxl_eq] at hpar_end
        have hS_ev_end := hS_even v_end
        let ST_sub : Finset E := T.filter (fun e => tail e = v_end ∨ head e = v_end)
        let SS_sub : Finset E := S.filter (fun e => tail e = v_end ∨ head e = v_end)
        have hsub_inc : ST_sub ⊆ SS_sub := Finset.filter_subset_filter _ hT_sub
        have hlt_inc : ST_sub.card < SS_sub.card := by
          have hle := Finset.card_le_card hsub_inc
          dsimp only [ST_sub] at hle ⊢
          dsimp only [SS_sub] at hle ⊢
          omega
        have hpos_sd : 0 < (SS_sub \ ST_sub).card := by
          have hun := Finset.card_union_of_disjoint (s := SS_sub \ ST_sub) (t := ST_sub)
            Finset.sdiff_disjoint
          rw [Finset.sdiff_union_of_subset hsub_inc] at hun
          omega
        rcases Finset.card_pos.mp hpos_sd with ⟨e_next, he_sd⟩
        have he_SS : e_next ∈ SS_sub := (Finset.mem_sdiff.mp he_sd).1
        have he_not_ST : e_next ∉ ST_sub := (Finset.mem_sdiff.mp he_sd).2
        have he_S : e_next ∈ S := (Finset.mem_filter.mp he_SS).1
        have he_inc : tail e_next = v_end ∨ head e_next = v_end := (Finset.mem_filter.mp he_SS).2
        have he_not_T : e_next ∉ T := fun hm =>
          he_not_ST (Finset.mem_filter.mpr ⟨hm, he_inc⟩)
        let w_next : V := if tail e_next = v_end then head e_next else tail e_next
        let p' : Fin (k + 1) → E := fun i => if hi : i.val < k then p ⟨i.val, hi⟩ else e_next
        let x' : Fin (k + 2) → V := fun j => if hj : j.val < k + 1 then x ⟨j.val, hj⟩ else w_next
        apply hk_max
        refine ⟨by omega, p', x', ?_, ?_, ?_⟩
        · intro i₁ i₂ hp_eq
          dsimp only [p'] at hp_eq
          by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
          · rw [dif_pos h1, dif_pos h2] at hp_eq
            have hval : i₁.val = i₂.val := congrArg (Fin.val : Fin k → ℕ) (hp_inj hp_eq)
            exact Fin.ext hval
          · rw [dif_pos h1, dif_neg h2] at hp_eq
            exact False.elim (he_not_T (hp_eq ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)))
          · rw [dif_neg h1, dif_pos h2] at hp_eq
            exact False.elim (he_not_T (hp_eq.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)))
          · exact Fin.ext (by omega)
        · intro i
          dsimp only [p']
          by_cases hi : i.val < k
          · rw [dif_pos hi]; exact hpS _
          · rw [dif_neg hi]; exact he_S
        · intro i
          dsimp only [p', x']
          by_cases hi : i.val < k
          · have hcs_lt : i.castSucc.val < k + 1 := by simp only [Fin.val_castSucc]; omega
            have hsc_lt : i.succ.val < k + 1 := by simp only [Fin.val_succ]; omega
            rw [dif_pos hi, dif_pos hcs_lt, dif_pos hsc_lt]
            have hcs_eq : (⟨i.castSucc.val, hcs_lt⟩ : Fin (k + 1)) = (⟨i.val, hi⟩ : Fin k).castSucc :=
              Fin.ext rfl
            have hsc_eq : (⟨i.succ.val, hsc_lt⟩ : Fin (k + 1)) = (⟨i.val, hi⟩ : Fin k).succ :=
              Fin.ext rfl
            rw [hcs_eq, hsc_eq]
            exact hpx ⟨i.val, hi⟩
          · have hi_eq : i.val = k := by omega
            have hcs_lt : i.castSucc.val < k + 1 := by simp only [Fin.val_castSucc]; omega
            have hsc_nlt : ¬ i.succ.val < k + 1 := by simp only [Fin.val_succ]; omega
            rw [dif_neg hi, dif_pos hcs_lt, dif_neg hsc_nlt]
            have hcs_last : (⟨i.castSucc.val, hcs_lt⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp [hi_eq])
            rw [hcs_last]
            change (tail e_next = v_end ∧ head e_next = w_next) ∨
              (head e_next = v_end ∧ tail e_next = w_next)
            dsimp only [w_next]
            by_cases ht_end : tail e_next = v_end
            · rw [if_pos ht_end]
              exact Or.inl ⟨ht_end, rfl⟩
            · rw [if_neg ht_end]
              rcases he_inc with ht_eq | hh_eq
              · exact False.elim (ht_end ht_eq)
              · exact Or.inr ⟨hh_eq, rfl⟩
      let stepFlow : Fin k → E → ℤ := fun i e =>
        if e = p i then (if head e = x i.succ then 1 else -1) else 0
      let gT : E → ℤ := fun e => ∑ i : Fin k, stepFlow i e
      have hgT_out : ∀ e ∉ T, gT e = 0 := by
        intro e he_not
        dsimp only [gT, stepFlow]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : e ≠ p i := fun h => he_not (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
        exact if_neg hne
      have hgT_in : ∀ e ∈ T, |gT e| = 1 := by
        intro e he_in
        rcases Finset.mem_image.mp he_in with ⟨i₀, _, rfl⟩
        have hsum_s : gT (p i₀) = stepFlow i₀ (p i₀) :=
          Finset.sum_eq_single i₀
            (fun i _ hi => by
              dsimp only [stepFlow]
              exact if_neg (fun h => hi (hp_inj h).symm))
            (fun habs => False.elim (habs (Finset.mem_univ i₀)))
        rw [hsum_s]
        dsimp only [stepFlow]
        rw [if_pos rfl]
        split_ifs <;> norm_num
      have hgT_net : ∀ v : V,
          (∑ e : E, ((if head e = v then gT e else 0) - (if tail e = v then gT e else 0))) = 0 := by
        intro v
        dsimp only [gT]
        rw [net_flow_finset_sum]
        have hstep_net : ∀ i : Fin k,
            (∑ e : E, ((if head e = v then stepFlow i e else 0) -
              (if tail e = v then stepFlow i e else 0))) =
              (if x i.succ = v then (1 : ℤ) else 0) - (if x i.castSucc = v then 1 else 0) := by
          intro i
          rw [Finset.sum_eq_single (p i)
            (fun e _ he_ne => by
              dsimp only [stepFlow]
              rw [if_neg he_ne]
              simp)
            (fun habs => False.elim (habs (Finset.mem_univ (p i))))]
          dsimp only [stepFlow]
          rw [if_pos rfl]
          have hne_th : tail (p i) ≠ head (p i) := hS_noloop (p i) (hpS i)
          rcases hpx i with ⟨ht_eq, hh_eq⟩ | ⟨hh_eq, ht_eq⟩
          · rw [ht_eq, hh_eq, if_pos rfl]
          · have hcs_ne : x i.castSucc ≠ x i.succ := by rw [← hh_eq, ← ht_eq]; exact hne_th.symm
            rw [ht_eq, hh_eq, if_neg hcs_ne]
            by_cases h1 : x i.castSucc = v
            · have hne2 : x i.succ ≠ v := fun h2 => hcs_ne (h1.trans h2.symm)
              rw [if_pos h1, if_pos h1, if_neg hne2, if_neg hne2]; ring
            · rw [if_neg h1, if_neg h1]
              by_cases h2 : x i.succ = v
              · rw [if_pos h2, if_pos h2]; ring
              · rw [if_neg h2, if_neg h2]
        rw [Finset.sum_congr rfl fun i _ => hstep_net i,
          sum_succ_sub_castSucc k (fun j => if x j = v then (1 : ℤ) else 0),
          hx_closed, sub_self]
      let R : Finset E := S \ T
      have hR_lt : R.card < n := by
        have hun := Finset.card_union_of_disjoint (s := R) (t := T) Finset.sdiff_disjoint
        dsimp only [R] at hun ⊢
        rw [Finset.sdiff_union_of_subset hT_sub, hScard, hT_card] at hun
        omega
      have hR_noloop : ∀ e ∈ R, tail e ≠ head e :=
        fun e he => hS_noloop e (Finset.mem_sdiff.mp he).1
      have hR_even : ∀ v : V, (R.filter (fun e => tail e = v ∨ head e = v)).card % 2 = 0 := by
        intro v
        let P_inc : E → Prop := fun e => tail e = v ∨ head e = v
        have hdisj_inc : Disjoint (R.filter P_inc) (T.filter P_inc) :=
          Finset.disjoint_left.mpr fun e heR heT =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp heR).1).2 (Finset.mem_filter.mp heT).1
        have hun_inc : R.filter P_inc ∪ T.filter P_inc = S.filter P_inc := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter, R, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨heS, _⟩, hp⟩ | ⟨heT, hp⟩)
            · exact ⟨heS, hp⟩
            · exact ⟨hT_sub heT, hp⟩
          · rintro ⟨heS, hp⟩
            by_cases heT : e ∈ T
            · exact Or.inr ⟨heT, hp⟩
            · exact Or.inl ⟨⟨heS, heT⟩, hp⟩
        have hcards_inc := Finset.card_union_of_disjoint hdisj_inc
        rw [hun_inc] at hcards_inc
        have hT_par := hT_inc_parity v
        rw [hx_closed] at hT_par
        have hS_par := hS_even v
        dsimp only [P_inc] at hcards_inc
        omega
      rcases ih R.card hR_lt R rfl hR_noloop hR_even with ⟨gR, hgR_out, hgR_in, hgR_net⟩
      let g : E → ℤ := fun e => gT e + gR e
      refine ⟨g, ?_, ?_, ?_⟩
      · intro e he_notS
        have he_notT : e ∉ T := fun hm => he_notS (hT_sub hm)
        have he_notR : e ∉ R := fun hm => he_notS (Finset.mem_sdiff.mp hm).1
        dsimp only [g]
        rw [hgT_out e he_notT, hgR_out e he_notR, add_zero]
      · intro e heS
        dsimp only [g]
        by_cases heT : e ∈ T
        · have he_notR : e ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 heT
          rw [hgR_out e he_notR, add_zero]
          exact hgT_in e heT
        · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨heS, heT⟩
          rw [hgT_out e heT, zero_add]
          exact hgR_in e heR
      · intro v
        dsimp only [g]
        rw [net_flow_add, hgT_net v, hgR_net v, add_zero]

private lemma eulerian_case {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hno_odd : ¬ ∃ v : V, Odd ((Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card)) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  classical
  let S₀ : Finset E := Finset.univ.filter (fun e => tail e ≠ head e)
  have hS₀_noloop : ∀ e ∈ S₀, tail e ≠ head e := fun e he => (Finset.mem_filter.mp he).2
  have hS₀_even : ∀ v : V, (S₀.filter (fun e => tail e = v ∨ head e = v)).card % 2 = 0 := by
    intro v
    let D : ℕ := (Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card
    have hD_even : D % 2 = 0 := by
      by_contra hmod
      apply hno_odd
      exact ⟨v, D / 2, by omega⟩
    let L : Finset E := Finset.univ.filter (fun e => tail e = head e ∧ head e = v)
    have hD_eq : D = (S₀.filter (fun e => tail e = v ∨ head e = v)).card + 2 * L.card := by
      dsimp only [D, S₀, L]
      rw [Finset.filter_filter, Finset.card_filter, Finset.card_filter,
        Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hth : tail e = head e
      · by_cases hh : head e = v
        · have ht : tail e = v := hth.trans hh
          rw [if_pos hh, if_pos ht, if_neg (fun h => h.1 hth), if_pos ⟨hth, hh⟩]; rfl
        · have ht : tail e ≠ v := fun h => hh (hth.symm.trans h)
          rw [if_neg hh, if_neg ht, if_neg (fun h => h.1 hth), if_neg (fun h => hh h.2)]; rfl
      · by_cases hh : head e = v
        · have ht : tail e ≠ v := fun h => hth (h.trans hh.symm)
          rw [if_pos hh, if_neg ht, if_pos ⟨hth, Or.inr hh⟩, if_neg (fun h => hth h.1)]; rfl
        · by_cases ht : tail e = v
          · rw [if_neg hh, if_pos ht, if_pos ⟨hth, Or.inl ht⟩, if_neg (fun h => hth h.1)]; rfl
          · rw [if_neg hh, if_neg ht,
              if_neg (fun h => h.2.elim ht hh), if_neg (fun h => hth h.1)]; rfl
    omega
  rcases eulerian_two_flow_on tail head S₀.card S₀ rfl hS₀_noloop hS₀_even with
    ⟨g₀, hg₀_out, hg₀_in, hg₀_net⟩
  let lp : E → ℤ := fun e => if tail e = head e then 1 else 0
  let f : E → ℤ := fun e => lp e + g₀ e
  refine ⟨f, ?_, flow_conservation_of_net_zero tail head f ?_⟩
  · intro e
    dsimp only [f, lp]
    by_cases hth : tail e = head e
    · have hnot : e ∉ S₀ := fun hm => (Finset.mem_filter.mp hm).2 hth
      rw [if_pos hth, hg₀_out e hnot]
      norm_num
    · have hin : e ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hth⟩
      rw [if_neg hth, zero_add, hg₀_in e hin]
      norm_num
  · intro v
    dsimp only [f]
    rw [net_flow_add, net_flow_loops tail head v, hg₀_net v, add_zero]

/-- Jaeger (1979): every `4`-edge-connected multigraph on `10 ≤ |V|` with an odd-degree vertex and a simple edge admits a nowhere-zero `4`-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    10 ≤ Fintype.card V → Bridgeless tail head → ¬ HasMinor tail head petersen →
    (∃ v : V, Odd ((Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card)) →
    (∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen (fun x y => ∃ e : E, e ∉ S ∧
        ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x))) u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

/-- Tutte's `4`-flow conjecture for Petersen-minor-free bridgeless multigraphs on `10 ≤ |V|` with an odd-degree vertex, a simple edge, and a `2`- or `3`-edge cut. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    10 ≤ Fintype.card V → Bridgeless tail head → ¬ HasMinor tail head petersen →
    (∃ v : V, Odd ((Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card)) →
    (∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ¬ (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen (fun x y => ∃ e : E, e ∉ S ∧
        ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x))) u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R1.H2 := by
  intro h1 h2 V E _ _ _ tail head hV10 hbr hno
  by_cases hodd : ∃ v : V, Odd ((Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card)
  · by_cases hsimp : ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
        ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))
    · by_cases h4ec : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
          Relation.ReflTransGen (fun x y => ∃ e : E, e ∉ S ∧
            ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x))) u w
      · exact h1 V E tail head hV10 hbr hno hodd hsimp h4ec
      · exact h2 V E tail head hV10 hbr hno hodd hsimp h4ec
    · exact no_simple_edge_case tail head hsimp
  · exact eulerian_case tail head hodd

end OMA.R_opg_4_flow_conjecture_R1_H2_R1
