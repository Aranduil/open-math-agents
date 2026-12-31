import OMAReductions.R_g_mms_universal_constant_R1_H2_R1
import Mathlib

-- Step g-mms-universal-constant.R1.H2.R1.H2: hypothesis H2 of reduction g-mms-universal-constant.R1.H2.R1
-- Credit: @minimumnz

/-!
Four-agent normalized ordered case of the maximin-share problem.
The divider offers one piece per remaining agent. An envy-free matching
ensures that each unmatched agent values each allocated piece below 4/5.
At three agents the fourth and fifth good bound controls the overshoot when
filling three bins. No bound for arbitrary n is assumed or proved here.
-/

section
open Finset
open OMA.S_g_mms_universal_constant

/-- A minimal set of pieces liked by at most as many agents gives an envy-free matching. -/
private theorem select_team (A : Finset (Fin 4)) (r : Fin 4 → Fin 4 → Prop) (d : Fin 4)
    (hd : d ∈ A) (hall : ∀ j ∈ A, r d j) :
    ∃ M ⊆ A, M.Nonempty ∧ ∃ f : Fin 4 → Fin 4, Set.InjOn f M ∧
      (∀ i ∈ M, f i ∈ A ∧ r i (f i)) ∧ ∀ i ∈ A \ M, ∀ j ∈ M, ¬ r i (f j) := by
  classical
  let N (T : Finset (Fin 4)) := A.filter fun i => ∃ j ∈ T, r i j
  obtain ⟨T, hT, hmin⟩ := exists_min_image
    (A.powerset.filter fun T => T.Nonempty ∧ (N T).card ≤ T.card) card
    ⟨A, by simpa [N] using ⟨⟨d, hd⟩, card_filter_le _ _⟩⟩
  simp only [mem_filter, mem_powerset, and_imp] at hT hmin
  obtain ⟨hTA, hne, hle⟩ := hT
  have : Nonempty T := hne.to_subtype
  have key : ∀ V ⊆ T, V.card ≤ (N V).card := fun V hV => by
    by_contra! h
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
    have h1 : 0 < (N V).card := card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, v, hv, hall v (hTA (hV hv))⟩⟩
    have h2 := card_erase_of_mem hv
    have h3 : (N (V.erase v)).card ≤ (N V).card := card_le_card <|
      monotone_filter_right _ fun i _ ⟨j, hj, h⟩ => ⟨j, mem_of_mem_erase hj, h⟩
    have := hmin _ ((erase_subset v V).trans (hV.trans hTA)) (card_pos.mp (by omega)) (by omega)
    have := card_le_card hV
    omega
  obtain ⟨g, hg, hgm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    fun j : T => A.filter (r · j)).mp fun U => by
    have := key (U.map (.subtype _)) (coe_subset.mp (map_subtype_subset U))
    rw [card_map] at this
    refine this.trans (card_le_card fun i hi => ?_)
    obtain ⟨hiA, _, hj, h⟩ := mem_filter.mp hi
    obtain ⟨j, hjU, rfl⟩ := mem_map.mp hj
    exact mem_biUnion.mpr ⟨j, hjU, mem_filter.mpr ⟨hiA, h⟩⟩
  have him : univ.image g = N T := eq_of_subset_of_card_le (fun i hi => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      have h := mem_filter.mp (hgm j)
      exact mem_filter.mpr ⟨h.1, j, j.2, h.2⟩)
    (by simpa [card_image_of_injective _ hg] using hle)
  have hf : ∀ i ∈ N T, g (Function.invFun g i) = i := fun i hi => by
    rw [← him] at hi
    obtain ⟨j, _, h⟩ := mem_image.mp hi
    exact Function.invFun_eq ⟨j, h⟩
  refine ⟨N T, filter_subset _ _, ⟨d, mem_filter.mpr ⟨hd, hne.imp fun j hj => ⟨hj, hall j (hTA hj)⟩⟩⟩,
    fun i => (Function.invFun g i).1, fun i hi j hj h => ?_, fun i hi => ⟨hTA (Subtype.prop _), ?_⟩,
    fun i hi j _ h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, _, (Function.invFun g j).2, h⟩)⟩
  · rw [← hf i hi, ← hf j hj, Subtype.val_injective h]
  · simpa only [hf i hi] using (mem_filter.mp (hgm (Function.invFun g i))).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/g-mms-universal-constant.R1.H2.R1.H1.lean
-- Credit: @andreafulcheri
/-- Extend an initial assignment greedily: a maximal one within the caps fills every bin. -/
private theorem fill {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) (A : Finset (Fin 4))
    (hnn : ∀ g, 0 ≤ v g) (d : ℝ) (cap : Fin 4 → ℝ) (a0 : Fin m → Option (Fin 4))
    (hcap : ∀ i ∈ A, 4/5 + d ≤ cap i)
    (h0 : ∀ i ∈ A, ∑ g ∈ S.filter (a0 · = some i), v g ≤ cap i)
    (hd : ∀ x ∈ S, a0 x = none ∧ v x ≤ d ∨ ∃ i ∈ A, a0 x = some i)
    (htot : ∑ i ∈ A, cap i ≤ ∑ g ∈ S, v g + d) :
    ∃ a : Fin m → Option (Fin 4), ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (a · = some i), v g := by
  classical
  obtain ⟨a, ⟨h1, h2⟩, hmax⟩ := Set.exists_max_image
    {a : Fin m → Option (Fin 4) | (∀ g, a0 g ≠ none → a g = a0 g) ∧
      ∀ i ∈ A, ∑ g ∈ S.filter (a · = some i), v g ≤ cap i}
    (fun a => (S.filter fun g => ∃ i ∈ A, a g = some i).card) (Set.toFinite _)
    ⟨a0, fun _ _ => rfl, h0⟩
  refine ⟨a, fun k hk => ?_⟩
  by_contra! hlt
  have full : ∀ x ∈ S, a x ∈ A.image some := fun x hx => by
    by_contra hn
    replace hn : ¬∃ i ∈ A, a x = some i := by simpa [eq_comm] using hn
    obtain ⟨h0x, hvx⟩ := (hd x hx).resolve_right fun ⟨i, hi, h⟩ => hn ⟨i, hi, (h1 x (by simp [h])).trans h⟩
    refine (hmax (Function.update a x (some k)) ⟨fun g hg => ?_, fun i hi => ?_⟩).not_gt
      (card_lt_card ((ssubset_iff_of_subset (monotone_filter_right S fun g _ h => ?_)).mpr
        ⟨x, mem_filter.mpr ⟨hx, k, hk, Function.update_self ..⟩, fun h => hn (mem_filter.mp h).2⟩))
    · rw [Function.update_of_ne, h1 g hg]
      rintro rfl
      exact hg h0x
    · by_cases h : i = k
      · subst h
        refine (sum_le_sum_of_subset_of_nonneg (t := insert x (S.filter (a · = some i)))
          (fun g hg => ?_) fun g _ _ => hnn g).trans ?_
        · obtain rfl | hg' := eq_or_ne g x
          · exact mem_insert_self ..
          · rw [mem_filter, Function.update_of_ne hg'] at hg
            exact mem_insert_of_mem (mem_filter.mpr hg)
        · rw [sum_insert (fun h : x ∈ S.filter (a · = some i) => hn ⟨i, hi, (mem_filter.mp h).2⟩)]
          linarith [hcap i hi]
      · refine (sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ => hnn g).trans (h2 i hi)
        obtain rfl | hg' := eq_or_ne g x
        · simp [Ne.symm h] at hg
        · simpa [Function.update_of_ne hg'] using hg
    · rwa [Function.update_of_ne]
      rintro rfl
      exact hn h
  have := single_le_sum (f := fun i => cap i - ∑ g ∈ S.filter (a · = some i), v g)
    (fun i hi => sub_nonneg.mpr (h2 i hi)) hk
  rw [sum_sub_distrib, ← sum_image (f := fun j => ∑ g ∈ S.filter (a · = j), v g)
    (Option.some_injective _).injOn, sum_fiberwise_of_maps_to full] at this
  linarith [hcap k hk]

open OMA.R_g_mms_universal_constant_R1_H2_R1 in
private theorem divider_cut {m : ℕ} (A : Finset (Fin 4))
    (S : Finset (Fin m)) (v : Fin m → ℝ) (P : Fin m → Fin 4)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ k, bundle v P k = 1)
    (hlt : ∀ g, v g < 4/5)
    (hpair : ∀ hm : 5 ≤ m, v ⟨3, by omega⟩ + v ⟨4, by omega⟩ < 4/5)
    (htot : ((A.card:ℝ)+1)*(4/5) ≤ ∑ g ∈ S, v g) :
    ∃ a : Fin m → Option (Fin 4), ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (a · = some i), v g := by
  obtain h | h | h : A.card ≤ 2 ∨ A.card = 3 ∨ A.card = 4 := by
    have := card_le_univ A; simp at this; omega
  · refine fill v S A hnn (4/5) (fun _ => 8/5) (fun _ => none) (fun _ _ => by norm_num)
      (fun _ _ => by simp; norm_num) (fun x _ => Or.inl ⟨rfl, (hlt x).le⟩) ?_
    have : (A.card:ℝ) ≤ 2 := by exact_mod_cast h
    rw [sum_const, nsmul_eq_mul]
    linarith
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h
    rw [h] at htot
    norm_num at htot
    have hm : 5 ≤ m := by
      have h1 := sum_le_sum fun g (_ : g ∈ univ) => (hlt g).le
      rw [← sum_bundle v P] at h1
      simp [hp] at h1
      exact_mod_cast (by linarith : (5:ℝ) ≤ m)
    let a0 (g : Fin m) : Option (Fin 4) :=
      if g.val = 0 then some x else if g.val = 1 then some y else if g.val < 4 then some z else none
    let d := v ⟨4, by omega⟩
    refine fill v S _ hnn d (fun i => max (4/5 + d) (∑ g ∈ S.filter (a0 · = some i), v g)) a0
      (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _) (fun g _ => ?_) ?_
    · by_cases hg : g.val < 4
      · right
        simp only [a0, hg]
        split_ifs <;> simp
      · exact Or.inl ⟨by simp [a0, hg, show g.val ≠ 0 by omega, show g.val ≠ 1 by omega],
          hanti (show (⟨4, by omega⟩ : Fin m) ≤ g from Nat.le_of_not_lt hg)⟩
    · have key (i : Fin 4) (T : Finset (Fin m)) (hT : ∀ g, a0 g = some i → g ∈ T) :
          ∑ g ∈ S.filter (a0 · = some i), v g ≤ ∑ g ∈ T, v g :=
        sum_le_sum_of_subset_of_nonneg (fun g hg => hT g (mem_filter.mp hg).2) fun g _ _ => hnn g
      have h1 := key x {⟨0, by omega⟩} fun g hg => by
        simp only [a0] at hg; split_ifs at hg <;> simp_all [Fin.ext_iff, eq_comm]
      have h2 := key y {⟨1, by omega⟩} fun g hg => by
        simp only [a0] at hg; split_ifs at hg <;> simp_all [Fin.ext_iff, eq_comm]
      have h3 := key z {⟨2, by omega⟩, ⟨3, by omega⟩} fun g hg => by
        simp only [a0] at hg; split_ifs at hg <;> simp_all [Fin.ext_iff, eq_comm]; omega
      rw [sum_singleton] at h1 h2
      rw [sum_pair (by simp)] at h3
      have h4 : v ⟨4, by omega⟩ ≤ v ⟨3, by omega⟩ := hanti (Nat.le_succ 3)
      have h5 := hpair hm
      have hx : max (4/5 + d) (∑ g ∈ S.filter (a0 · = some x), v g) ≤ 4/5 + d :=
        max_le le_rfl (by linarith [hlt ⟨0, by omega⟩, hnn ⟨4, by omega⟩])
      have hy : max (4/5 + d) (∑ g ∈ S.filter (a0 · = some y), v g) ≤ 4/5 + d :=
        max_le le_rfl (by linarith [hlt ⟨1, by omega⟩, hnn ⟨4, by omega⟩])
      have hz : max (4/5 + d) (∑ g ∈ S.filter (a0 · = some z), v g) ≤ 8/5 - d :=
        max_le (by linarith) (by linarith [hlt ⟨2, by omega⟩])
      rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simpa), sum_singleton]
      linarith
  · rw [eq_univ_of_card A h] at htot ⊢
    refine fill v S univ hnn 0 (fun _ => 1) (fun g => some (P g)) (fun _ _ => by norm_num)
      (fun i _ => ?_) (fun x _ => Or.inr ⟨P x, mem_univ _, rfl⟩) ?_
    · exact (sum_le_sum_of_subset_of_nonneg (t := univ.filter (P · = i)) (by simp [subset_iff])
        fun g _ _ => hnn g).trans_eq (hp i)
    · norm_num at htot ⊢
      linarith

/-- Each active agent still values the remaining goods at (k+1)·4/5 or more. -/
private theorem divide {m : ℕ} (w : Fin 4 → Fin m → ℝ) (P : Fin 4 → Fin m → Fin 4)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 5 ≤ m) (i : Fin 4), w i ⟨3, by omega⟩ + w i ⟨4, by omega⟩ < 4/5)
    (A : Finset (Fin 4)) (S : Finset (Fin m))
    (htot : ∀ i ∈ A, ((A.card:ℝ)+1)*(4/5) ≤ ∑ g ∈ S, w i g) :
    ∃ b : Fin m → Fin 4, ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (fun g => b g = i), w i g := by
  classical
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    obtain rfl | ⟨d, hd⟩ := A.eq_empty_or_nonempty
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨c, hc⟩ := divider_cut A S (w d) (P d) (hnn d) (hanti d) (hp d) (hlt d)
      (fun h => hpair h d) (htot d hd)
    obtain ⟨M, hM, hne, f, inj, ok, cheap⟩ := select_team A
      (fun i j => 4/5 ≤ ∑ g ∈ S.filter (c · = some j), w i g) d hd hc
    let F j := some (f j)
    have inj' : Set.InjOn F M := (Option.some_injective _).comp_injOn inj
    obtain ⟨b, hb⟩ := ih (A \ M) (sdiff_ssubset hM hne) (S.filter (c · ∉ M.image F)) fun i hi => by
      have h1 := sum_filter_add_sum_filter_not S (c · ∈ M.image F) (w i)
      rw [← sum_fiberwise_eq_sum_filter, sum_image inj'] at h1
      have h2 := sum_le_card_nsmul M (fun j => ∑ g ∈ S.filter (c · = F j), w i g) (4/5)
        fun j hj => (not_le.mp (cheap i hi j hj)).le
      have h3 : ((A \ M).card:ℝ) + M.card = A.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hM
      rw [nsmul_eq_mul] at h2
      linarith [htot i (mem_sdiff.mp hi).1]
    refine ⟨fun g => if c g ∈ M.image F then Function.invFunOn F M (c g) else b g, fun i hi => ?_⟩
    by_cases h : i ∈ M
    · refine (ok i h).2.trans (sum_le_sum_of_subset_of_nonneg
        (monotone_filter_right _ fun g _ hg => ?_) fun g _ _ => hnn i g)
      dsimp only
      rw [hg]
      exact (if_pos (mem_image_of_mem F h)).trans (inj'.leftInvOn_invFunOn h)
    · refine (hb i (mem_sdiff.mpr ⟨hi, h⟩)).trans
        (sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ => hnn i g)
      simp only [mem_filter] at hg ⊢
      exact ⟨hg.1.1, (if_neg hg.1.2).trans hg.2⟩

theorem OMA.solution : OMA.R_g_mms_universal_constant_R1_H2_R1.H2 := by
  intro m w P hnn hanti hp hlt hpair
  obtain ⟨a, ha⟩ := divide w P hnn hanti hp hlt hpair univ univ fun i _ => by
    rw [← OMA.R_g_mms_universal_constant_R1_H2_R1.sum_bundle (w i) (P i)]
    norm_num [hp]
  exact ⟨a, fun i => ha i (mem_univ i)⟩

end
