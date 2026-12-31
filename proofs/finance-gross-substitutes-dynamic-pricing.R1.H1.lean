import OMAReductions.R_finance_gross_substitutes_dynamic_pricing_R1
import Mathlib

/-!
Proof of `OMA.R_finance_gross_substitutes_dynamic_pricing_R1.H1`:
for every finite item set `M`, `n >= 2` buyers, and additive gross-substitutes
valuations `v i S = sum_{x in S} v i {x}`, the Vickrey midpoint prices
`p x = (w (i* x) x + w (j* x) x) / 2` (average of the highest and second-highest
buyer valuations for item `x`) ensure that every demanded bundle of every buyer
extends to a welfare-optimal allocation.
-/


open OMA.S_finance_gross_substitutes_dynamic_pricing
open Finset

theorem OMA.solution : OMA.R_finance_gross_substitutes_dynamic_pricing_R1.H1 := by
  intro M _ _ n hn v hv hadd
  classical
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, by omega⟩, mem_univ _⟩
  let w : Fin n → M → ℝ := fun i x => v i {x}
  have hw_nonneg : ∀ i x, 0 ≤ w i x := fun i x => (hv i).1.1 {x}
  have hi_exists : ∀ x : M, ∃ i : Fin n, ∀ j : Fin n, w j x ≤ w i x := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w j x) hnonempty
    exact ⟨i, fun j => hi j (mem_univ j)⟩
  choose iStar hiStar using hi_exists
  have hj_exists : ∀ x : M, ∃ j : Fin n, j ≠ iStar x ∧ ∀ k : Fin n, k ≠ iStar x → w k x ≤ w j x := by
    intro x
    have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hne : (Finset.univ.erase (iStar x)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ _)]
      omega
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.univ.erase (iStar x)) (fun k => w k x) hne
    refine ⟨j, (mem_erase.mp hj_mem).1, fun k hk => hj_max k (mem_erase.mpr ⟨hk, mem_univ k⟩)⟩
  choose jStar hjStar_ne hjStar_max using hj_exists
  let p : M → ℝ := fun x => (w (iStar x) x + w (jStar x) x) / 2
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x => by
    dsimp only [p]
    linarith [hw_nonneg (iStar x) x, hw_nonneg (jStar x) x]
  refine ⟨p, hp_nonneg, ?_⟩
  intro i S hS
  have hmem_ge : ∀ x ∈ S, p x ≤ w i x := by
    intro x hx
    have h := hS (S.erase x)
    rw [hadd i S, hadd i (S.erase x)] at h
    unfold price at h
    have hs1 : ∑ y ∈ S, w i y = ∑ y ∈ S.erase x, w i y + w i x :=
      (Finset.sum_erase_add S (fun y => w i y) hx).symm
    have hs2 : ∑ y ∈ S, p y = ∑ y ∈ S.erase x, p y + p x :=
      (Finset.sum_erase_add S p hx).symm
    change ∑ y ∈ S.erase x, w i y - ∑ y ∈ S.erase x, p y ≤
      ∑ y ∈ S, w i y - ∑ y ∈ S, p y at h
    linarith
  have hnotmem_le : ∀ x ∉ S, w i x ≤ p x := by
    intro x hx
    have h := hS (insert x S)
    rw [hadd i S, hadd i (insert x S)] at h
    unfold price at h
    rw [Finset.sum_insert hx, Finset.sum_insert hx] at h
    change w i x + ∑ y ∈ S, w i y - (p x + ∑ y ∈ S, p y) ≤
      ∑ y ∈ S, w i y - ∑ y ∈ S, p y at h
    linarith
  have hmem_opt : ∀ x ∈ S, w i x = w (iStar x) x := by
    intro x hx
    have hle1 : w i x ≤ w (iStar x) x := hiStar x i
    have hge := hmem_ge x hx
    by_cases hi : i = iStar x
    · rw [hi]
    · have hle2 : w i x ≤ w (jStar x) x := hjStar_max x i hi
      have hle3 : w (jStar x) x ≤ w (iStar x) x := hiStar x (jStar x)
      dsimp only [p] at hge
      linarith
  have hnotmem_tie : ∀ x ∉ S, i = iStar x → w (jStar x) x = w (iStar x) x := by
    intro x hx hi
    have hle := hnotmem_le x hx
    rw [hi] at hle
    have hle2 : w (jStar x) x ≤ w (iStar x) x := hiStar x (jStar x)
    dsimp only [p] at hle
    linarith
  let owner : M → Fin n := fun x => if i = iStar x then jStar x else iStar x
  have howner_ne : ∀ x, owner x ≠ i := by
    intro x
    dsimp only [owner]
    split_ifs with hi
    · rw [hi]; exact hjStar_ne x
    · exact Ne.symm hi
  let A : Fin n → Finset M := fun k =>
    if k = i then S else Finset.univ.filter fun x => x ∉ S ∧ owner x = k
  have hAi : A i = S := if_pos rfl
  have hA_alloc : IsAllocation A := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    dsimp only [A] at hxa hxb
    split_ifs at hxa hxb with ha hb
    · exact hab (ha.trans hb.symm)
    · exact (mem_filter.mp hxb).2.1 hxa
    · exact (mem_filter.mp hxa).2.1 hxb
    · exact hab (((mem_filter.mp hxa).2.2).symm.trans (mem_filter.mp hxb).2.2)
  have hA_sum : ∑ k : Fin n, v k (A k) = ∑ x : M, w (iStar x) x := by
    have hstep : ∀ k : Fin n, v k (A k) = ∑ x ∈ A k, w (iStar x) x := by
      intro k
      rw [hadd k (A k)]
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [A] at hx
      split_ifs at hx with hk
      · subst hk; exact hmem_opt x hx
      · obtain ⟨_, hxS, hown⟩ := mem_filter.mp hx
        dsimp only [owner] at hown
        split_ifs at hown with hi
        · rw [← hown]; exact hnotmem_tie x hxS hi
        · rw [← hown]
    simp_rw [hstep]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) A :=
      fun a _ b _ hab => hA_alloc a b hab
    rw [← Finset.sum_biUnion hdisj]
    have hunion : Finset.univ.biUnion A = Finset.univ := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, iff_true]
      by_cases hx : x ∈ S
      · exact ⟨i, by rw [hAi]; exact hx⟩
      · refine ⟨owner x, ?_⟩
        dsimp only [A]
        rw [if_neg (howner_ne x)]
        exact mem_filter.mpr ⟨mem_univ x, hx, rfl⟩
    rw [hunion]
  refine ⟨A, ⟨hA_alloc, ?_⟩, hAi⟩
  intro B hB
  rw [hA_sum]
  have hB_le : ∑ k : Fin n, v k (B k) ≤ ∑ k : Fin n, ∑ x ∈ B k, w (iStar x) x := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hadd k (B k)]
    exact Finset.sum_le_sum fun x _ => hiStar x k
  have hdisjB : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) B :=
    fun a _ b _ hab => hB a b hab
  have hB_union : ∑ k : Fin n, ∑ x ∈ B k, w (iStar x) x =
      ∑ x ∈ Finset.univ.biUnion B, w (iStar x) x :=
    (Finset.sum_biUnion hdisjB).symm
  have hsub : ∑ x ∈ Finset.univ.biUnion B, w (iStar x) x ≤ ∑ x : M, w (iStar x) x :=
    Finset.sum_le_univ_sum_of_nonneg fun x => hw_nonneg (iStar x) x
  linarith


