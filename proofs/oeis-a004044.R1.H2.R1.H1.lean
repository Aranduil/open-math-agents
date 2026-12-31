import OMAReductions.R_oeis_a004044_R1_H2_R1

namespace On01A004044

open OMA.S_oeis_a004044 Finset

private def Slice (S : Finset (Fin 5)) (g : Fin 5 → Fin 3) : Finset (Fin 5 → Fin 3) :=
  Finset.univ.filter fun x => ∀ i ∈ S, x i = g i

private lemma card_slice (S : Finset (Fin 5)) (g : Fin 5 → Fin 3) :
    (Slice S g).card = 3 ^ (5 - S.card) := by
  classical
  have heq : Slice S g = (Finset.univ.filter fun x : Fin 5 → Fin 3 => ∀ i ∈ S, x i = g i) := rfl
  rw [heq]
  have hc : Fintype.card {x : Fin 5 → Fin 3 // ∀ i ∈ S, x i = g i} =
      Fintype.card ({i : Fin 5 // i ∉ S} → Fin 3) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x i => x.1 i.1
        invFun := fun y =>
          ⟨fun i => if hi : i ∈ S then g i else y ⟨i, hi⟩,
            fun i hi => dif_pos hi⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext i
          dsimp
          split_ifs with hi
          · exact (hx i hi).symm
          · rfl
        right_inv := fun y => by
          funext ⟨i, hi⟩
          dsimp
          exact dif_neg hi }
  rw [← Fintype.card_subtype]
  rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma card_slice_eq (S : Finset (Fin 5)) (g : Fin 5 → Fin 3) :
    (Slice S g).card = 3 ^ (5 - S.card) := card_slice S g

private lemma hammingDist_le_one_iff_update {x w : Fin 5 → Fin 3} :
    hammingDist x w ≤ 1 ↔ x = w ∨ ∃ j : Fin 5, x j ≠ w j ∧ x = Function.update w j (x j) := by
  constructor
  · intro h
    by_cases hxw : x = w
    · exact Or.inl hxw
    · right
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxw
      refine ⟨j, hj, ?_⟩
      funext l
      by_cases hlj : l = j
      · subst l; simp
      · rw [Function.update_of_ne hlj]
        by_contra hne
        have hsub : ({j, l} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun i => x i ≠ w i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [hj, hne]
        have h2 : 2 ≤ hammingDist x w := by
          calc
            2 = ({j, l} : Finset (Fin 5)).card := (Finset.card_pair (Ne.symm hlj)).symm
            _ ≤ _ := Finset.card_le_card hsub
        omega
  · rintro (rfl | ⟨j, _, hx⟩)
    · simp
    · calc
        hammingDist x w = hammingDist (Function.update w j (x j)) w := by conv_lhs => rw [hx]
        _ ≤ ({j} : Finset (Fin 5)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_singleton]
          by_contra hij
          exact hi (Function.update_of_ne hij _ w)
        _ = 1 := Finset.card_singleton j

private lemma cov_subcube_bound (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    (S : Finset (Fin 5)) (g : Fin 5 → Fin 3) :
    3 ^ (5 - S.card) ≤
      (1 + 2 * (5 - S.card)) * (C.filter fun w => ∀ i ∈ S, w i = g i).card +
        ∑ i ∈ S, (C.filter fun w => w i ≠ g i ∧ ∀ j ∈ S, j ≠ i → w j = g j).card := by
  classical
  let cover (w : Fin 5 → Fin 3) : Finset (Fin 5 → Fin 3) :=
    (Slice S g).filter fun x => hammingDist x w ≤ 1
  have hsub : Slice S g ⊆ C.biUnion cover := by
    intro x hx
    obtain ⟨w, hwC, hxw⟩ := hcov x
    exact Finset.mem_biUnion.mpr ⟨w, hwC, Finset.mem_filter.mpr ⟨hx, hxw⟩⟩
  have hcard_le : (Slice S g).card ≤ ∑ w ∈ C, (cover w).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpt : ∀ w ∈ C,
      (cover w).card ≤
        (if ∀ i ∈ S, w i = g i then 1 + 2 * (5 - S.card) else 0) +
          ∑ i ∈ S, (if w i ≠ g i ∧ ∀ j ∈ S, j ≠ i → w j = g j then 1 else 0) := by
    intro w _
    by_cases hw : ∀ i ∈ S, w i = g i
    · rw [if_pos hw]
      have hcov_sub : cover w ⊆
          insert w ((Finset.univ \ S).biUnion fun j =>
            (Finset.univ.erase (w j)).image (Function.update w j)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hxS, hdist⟩ := hx
        rcases hammingDist_le_one_iff_update.mp hdist with rfl | ⟨j, hjne, hupd⟩
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩)
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjS => hjne ?_⟩
            rw [Slice, Finset.mem_filter] at hxS
            exact (hxS.2 j hjS).trans (hw j hjS).symm
          · exact Finset.mem_image.mpr
              ⟨x j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩, hupd.symm⟩
      have hc1 : (cover w).card ≤
          ((Finset.univ \ S).biUnion fun j =>
            (Finset.univ.erase (w j)).image (Function.update w j)).card + 1 :=
        (Finset.card_le_card hcov_sub).trans (Finset.card_insert_le _ _)
      have hc2 : ((Finset.univ \ S).biUnion fun j =>
            (Finset.univ.erase (w j)).image (Function.update w j)).card ≤
          2 * (5 - S.card) := by
        calc
          _ ≤ ∑ j ∈ Finset.univ \ S,
              ((Finset.univ.erase (w j)).image (Function.update w j)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.univ \ S, 2 := by
            apply Finset.sum_le_sum
            intro j _
            calc
              _ ≤ (Finset.univ.erase (w j)).card := Finset.card_image_le
              _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          _ = (Finset.univ \ S).card * 2 := Finset.sum_const _
          _ = 2 * (5 - S.card) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, mul_comm]
      omega
    · rw [if_neg hw, zero_add]
      push Not at hw
      obtain ⟨i, hiS, hine⟩ := hw
      by_cases hother : ∀ j ∈ S, j ≠ i → w j = g j
      · have hsingleton : cover w ⊆ {Function.update w i (g i)} := by
          intro x hx
          rw [Finset.mem_filter, Slice, Finset.mem_filter] at hx
          obtain ⟨⟨_, hxS⟩, hdist⟩ := hx
          rcases hammingDist_le_one_iff_update.mp hdist with rfl | ⟨j, hjne, hupd⟩
          · exact absurd (hxS i hiS) hine
          · have hij : i = j := by
              by_contra hne
              have hx_eq : x i = w i := by rw [hupd, Function.update_of_ne hne]
              exact hine (hx_eq.symm.trans (hxS i hiS))
            subst j
            simp only [Finset.mem_singleton]
            rw [hupd, hxS i hiS]
        have hle1 : (cover w).card ≤ 1 :=
          (Finset.card_le_card hsingleton).trans (Finset.card_singleton _).le
        have hterm : 1 ≤ ∑ i' ∈ S, (if w i' ≠ g i' ∧ ∀ j ∈ S, j ≠ i' → w j = g j then 1 else 0) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS |>.trans'
            (by rw [if_pos ⟨hine, hother⟩])
        exact hle1.trans hterm
      · push Not at hother
        obtain ⟨j, hjS, hji, hjne⟩ := hother
        have hempty : cover w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_filter, Slice, Finset.mem_filter] at hx
          obtain ⟨⟨_, hxS⟩, hdist⟩ := hx
          have hsub2 : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun l => x l ≠ w l) := by
            intro l hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hl with rfl | rfl
            · exact fun h => hine (h.symm.trans (hxS _ hiS))
            · exact fun h => hjne (h.symm.trans (hxS _ hjS))
          have h2 : 2 ≤ hammingDist x w := by
            calc
              2 = ({i, j} : Finset (Fin 5)).card := (Finset.card_pair hji.symm).symm
              _ ≤ _ := Finset.card_le_card hsub2
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
  have hsum : (Slice S g).card ≤
      (1 + 2 * (5 - S.card)) * (C.filter fun w => ∀ i ∈ S, w i = g i).card +
        ∑ i ∈ S, (C.filter fun w => w i ≠ g i ∧ ∀ j ∈ S, j ≠ i → w j = g j).card := by
    calc
      (Slice S g).card ≤ ∑ w ∈ C, (cover w).card := hcard_le
      _ ≤ ∑ w ∈ C, ((if ∀ i ∈ S, w i = g i then 1 + 2 * (5 - S.card) else 0) +
            ∑ i ∈ S, (if w i ≠ g i ∧ ∀ j ∈ S, j ≠ i → w j = g j then 1 else 0)) :=
        Finset.sum_le_sum hpt
      _ = (∑ w ∈ C, if ∀ i ∈ S, w i = g i then 1 + 2 * (5 - S.card) else 0) +
            ∑ i ∈ S, ∑ w ∈ C, (if w i ≠ g i ∧ ∀ j ∈ S, j ≠ i → w j = g j then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = _ := by
        congr 1
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  simpa only [card_slice] using hsum

private def cCount (C : Finset (Fin 5 → Fin 3)) (i : Fin 5) (a : Fin 3) : ℕ :=
  (C.filter fun w => w i = a).card

private def dCount (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (a b : Fin 3) : ℕ :=
  (C.filter fun w => w i = a ∧ w j = b).card

private def tCount (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (a b c : Fin 3) : ℕ :=
  (C.filter fun w => w i = a ∧ w j = b ∧ w k = c).card

private lemma filter_erase_split (C : Finset (Fin 5 → Fin 3)) (P Q : (Fin 5 → Fin 3) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (C.filter fun w => ¬ P w ∧ Q w).card + (C.filter fun w => P w ∧ Q w).card =
      (C.filter Q).card := by
  have hdisj : Disjoint (C.filter fun w => ¬ P w ∧ Q w) (C.filter fun w => P w ∧ Q w) := by
    rw [Finset.disjoint_filter]
    intro w _ ⟨hn, _⟩ ⟨hp, _⟩
    exact hn hp
  have hunion : (C.filter fun w => ¬ P w ∧ Q w) ∪ (C.filter fun w => P w ∧ Q w) = C.filter Q := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma bound1 (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    (i : Fin 5) (a : Fin 3) : 81 ≤ 8 * cCount C i a + C.card := by
  have h := cov_subcube_bound C hcov {i} (fun _ => a)
  simp only [Finset.card_singleton, Finset.sum_singleton] at h
  have hc1 : (C.filter fun w => ∀ l ∈ ({i} : Finset (Fin 5)), w l = a).card = cCount C i a := by
    congr 1; ext w; simp
  have hc2 : (C.filter fun w => w i ≠ a ∧ ∀ j ∈ ({i} : Finset (Fin 5)), j ≠ i → w j = a).card =
      C.card - cCount C i a := by
    have hs := filter_erase_split C (fun w => w i = a) (fun _ => True)
    have heq1 : (C.filter fun w => w i ≠ a ∧ ∀ j ∈ ({i} : Finset (Fin 5)), j ≠ i → w j = a) =
        C.filter fun w => ¬ (w i = a) ∧ True := by
      ext w; simp
    have heq2 : (C.filter fun w => w i = a ∧ True) = C.filter fun w => w i = a := by
      ext w; simp
    have heq3 : (C.filter fun _ => True) = C := by ext w; simp
    rw [heq2, heq3] at hs
    rw [heq1]
    change _ = C.card - cCount C i a
    unfold cCount
    omega
  rw [hc1, hc2] at h
  have hle : cCount C i a ≤ C.card := Finset.card_filter_le _ _
  omega

private lemma bound2 (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    {i j : Fin 5} (hij : i ≠ j) (a b : Fin 3) :
    27 ≤ 5 * dCount C i j a b + cCount C i a + cCount C j b := by
  let g : Fin 5 → Fin 3 := fun l => if l = i then a else b
  have hgi : g i = a := if_pos rfl
  have hgj : g j = b := if_neg hij.symm
  have h := cov_subcube_bound C hcov {i, j} g
  rw [Finset.card_pair hij, Finset.sum_pair hij] at h
  have hd : (C.filter fun w => ∀ l ∈ ({i, j} : Finset (Fin 5)), w l = g l).card = dCount C i j a b := by
    congr 1; ext w
    simp [hgi, hgj]
  have hdi : (C.filter fun w => w i ≠ g i ∧ ∀ l ∈ ({i, j} : Finset (Fin 5)), l ≠ i → w l = g l).card =
      cCount C j b - dCount C i j a b := by
    have hs := filter_erase_split C (fun w => w i = a) (fun w => w j = b)
    have h1 : (C.filter fun w => w i ≠ g i ∧ ∀ l ∈ ({i, j} : Finset (Fin 5)), l ≠ i → w l = g l) =
        C.filter fun w => ¬ (w i = a) ∧ w j = b := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hgi]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨h1', h2' j (Or.inr rfl) hij.symm |>.trans hgj⟩
      · rintro ⟨h1', h2'⟩
        refine ⟨h1', fun l hl hli => ?_⟩
        rcases hl with rfl | rfl
        · exact absurd rfl hli
        · exact h2'.trans hgj.symm
    rw [h1]
    change _ = cCount C j b - dCount C i j a b
    unfold cCount dCount
    omega
  have hdj : (C.filter fun w => w j ≠ g j ∧ ∀ l ∈ ({i, j} : Finset (Fin 5)), l ≠ j → w l = g l).card =
      cCount C i a - dCount C i j a b := by
    have hs := filter_erase_split C (fun w => w j = b) (fun w => w i = a)
    have h1 : (C.filter fun w => w j ≠ g j ∧ ∀ l ∈ ({i, j} : Finset (Fin 5)), l ≠ j → w l = g l) =
        C.filter fun w => ¬ (w j = b) ∧ w i = a := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hgj]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨h1', h2' i (Or.inl rfl) hij |>.trans hgi⟩
      · rintro ⟨h1', h2'⟩
        refine ⟨h1', fun l hl hlj => ?_⟩
        rcases hl with rfl | rfl
        · exact h2'.trans hgi.symm
        · exact absurd rfl hlj
    rw [h1]
    change _ = cCount C i a - dCount C i j a b
    unfold cCount dCount
    have hswap : (C.filter fun w => w j = b ∧ w i = a) = C.filter fun w => w i = a ∧ w j = b := by
      ext w; simp [and_comm]
    rw [hswap] at hs
    omega
  have hle1 : dCount C i j a b ≤ cCount C i a := Finset.card_le_card (by
    intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
  have hle2 : dCount C i j a b ≤ cCount C j b := Finset.card_le_card (by
    intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩)
  rw [hd, hdi, hdj] at h
  omega

private lemma bound3 (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : Fin 3) :
    9 ≤ 2 * tCount C i j k a b c + dCount C i j a b + dCount C j k b c + dCount C i k a c := by
  let g : Fin 5 → Fin 3 := fun l => if l = i then a else if l = j then b else c
  have hgi : g i = a := if_pos rfl
  have hgj : g j = b := by dsimp [g]; rw [if_neg hij.symm, if_pos rfl]
  have hgk : g k = c := by dsimp [g]; rw [if_neg hik.symm, if_neg hjk.symm]
  have h := cov_subcube_bound C hcov {i, j, k} g
  have hcard3 : ({i, j, k} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hsum3 : ∀ f : Fin 5 → ℕ, ∑ l ∈ ({i, j, k} : Finset (Fin 5)), f l = f i + f j + f k := by
    intro f
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    omega
  rw [hcard3, hsum3] at h
  have ht : (C.filter fun w => ∀ l ∈ ({i, j, k} : Finset (Fin 5)), w l = g l).card =
      tCount C i j k a b c := by
    congr 1; ext w; simp [hgi, hgj, hgk]
  have hti : (C.filter fun w => w i ≠ g i ∧ ∀ l ∈ ({i, j, k} : Finset (Fin 5)), l ≠ i → w l = g l).card =
      dCount C j k b c - tCount C i j k a b c := by
    have hs := filter_erase_split C (fun w => w i = a) (fun w => w j = b ∧ w k = c)
    have h1 : (C.filter fun w => w i ≠ g i ∧ ∀ l ∈ ({i, j, k} : Finset (Fin 5)), l ≠ i → w l = g l) =
        C.filter fun w => ¬ (w i = a) ∧ (w j = b ∧ w k = c) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hgi]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨h1', (h2' j (Or.inr (Or.inl rfl)) hij.symm).trans hgj,
          (h2' k (Or.inr (Or.inr rfl)) hik.symm).trans hgk⟩
      · rintro ⟨h1', h2', h3'⟩
        refine ⟨h1', fun l hl hli => ?_⟩
        rcases hl with rfl | rfl | rfl
        · exact absurd rfl hli
        · exact h2'.trans hgj.symm
        · exact h3'.trans hgk.symm
    rw [h1]
    change _ = dCount C j k b c - tCount C i j k a b c
    unfold dCount tCount
    have ha : (C.filter fun w => w i = a ∧ (w j = b ∧ w k = c)) =
        C.filter fun w => w i = a ∧ w j = b ∧ w k = c := by ext w; simp
    rw [ha] at hs
    omega
  have htj : (C.filter fun w => w j ≠ g j ∧ ∀ l ∈ ({i, j, k} : Finset (Fin 5)), l ≠ j → w l = g l).card =
      dCount C i k a c - tCount C i j k a b c := by
    have hs := filter_erase_split C (fun w => w j = b) (fun w => w i = a ∧ w k = c)
    have h1 : (C.filter fun w => w j ≠ g j ∧ ∀ l ∈ ({i, j, k} : Finset (Fin 5)), l ≠ j → w l = g l) =
        C.filter fun w => ¬ (w j = b) ∧ (w i = a ∧ w k = c) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hgj]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨h1', (h2' i (Or.inl rfl) hij).trans hgi,
          (h2' k (Or.inr (Or.inr rfl)) hjk.symm).trans hgk⟩
      · rintro ⟨h1', h2', h3'⟩
        refine ⟨h1', fun l hl hlj => ?_⟩
        rcases hl with rfl | rfl | rfl
        · exact h2'.trans hgi.symm
        · exact absurd rfl hlj
        · exact h3'.trans hgk.symm
    rw [h1]
    change _ = dCount C i k a c - tCount C i j k a b c
    unfold dCount tCount
    have ha : (C.filter fun w => w j = b ∧ (w i = a ∧ w k = c)) =
        C.filter fun w => w i = a ∧ w j = b ∧ w k = c := by ext w; simp; tauto
    rw [ha] at hs
    omega
  have htk : (C.filter fun w => w k ≠ g k ∧ ∀ l ∈ ({i, j, k} : Finset (Fin 5)), l ≠ k → w l = g l).card =
      dCount C i j a b - tCount C i j k a b c := by
    have hs := filter_erase_split C (fun w => w k = c) (fun w => w i = a ∧ w j = b)
    have h1 : (C.filter fun w => w k ≠ g k ∧ ∀ l ∈ ({i, j, k} : Finset (Fin 5)), l ≠ k → w l = g l) =
        C.filter fun w => ¬ (w k = c) ∧ (w i = a ∧ w j = b) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hgk]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1', h2'⟩
        exact ⟨h1', (h2' i (Or.inl rfl) hik).trans hgi,
          (h2' j (Or.inr (Or.inl rfl)) hjk).trans hgj⟩
      · rintro ⟨h1', h2', h3'⟩
        refine ⟨h1', fun l hl hlk => ?_⟩
        rcases hl with rfl | rfl | rfl
        · exact h2'.trans hgi.symm
        · exact h3'.trans hgj.symm
        · exact absurd rfl hlk
    rw [h1]
    change _ = dCount C i j a b - tCount C i j k a b c
    unfold dCount tCount
    have ha : (C.filter fun w => w k = c ∧ (w i = a ∧ w j = b)) =
        C.filter fun w => w i = a ∧ w j = b ∧ w k = c := by ext w; simp; tauto
    rw [ha] at hs
    omega
  have hle1 : tCount C i j k a b c ≤ dCount C j k b c := Finset.card_le_card (by
    intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩)
  have hle2 : tCount C i j k a b c ≤ dCount C i k a c := Finset.card_le_card (by
    intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
  have hle3 : tCount C i j k a b c ≤ dCount C i j a b := Finset.card_le_card (by
    intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1, hw.2.2.1⟩)
  rw [ht, hti, htj, htk] at h
  omega

private lemma sum_cCount (C : Finset (Fin 5 → Fin 3)) (i : Fin 5) :
    cCount C i 0 + cCount C i 1 + cCount C i 2 = C.card := by
  have hc : ∑ a : Fin 3, (C.filter fun w => w i = a).card = C.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ ha hb
      exact hab (ha.symm.trans hb)
  rw [Fin.sum_univ_three] at hc
  simpa only [cCount, add_assoc] using hc

private lemma sum_dCount_row (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (a : Fin 3) :
    dCount C i j a 0 + dCount C i j a 1 + dCount C i j a 2 = cCount C i a := by
  have hd : ∑ b : Fin 3, (C.filter fun w => w i = a ∧ w j = b).card = (C.filter fun w => w i = a).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro b _ b' _ hbb'
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ ⟨_, hb⟩ ⟨_, hb'⟩
      exact hbb' (hb.symm.trans hb')
  rw [Fin.sum_univ_three] at hd
  simpa only [dCount, cCount, add_assoc] using hd

private lemma sum_dCount_col (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (b : Fin 3) :
    dCount C i j 0 b + dCount C i j 1 b + dCount C i j 2 b = cCount C j b := by
  have hd : ∑ a : Fin 3, (C.filter fun w => w i = a ∧ w j = b).card = (C.filter fun w => w j = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp [and_comm]
    · intro a _ a' _ haa'
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ ⟨ha, _⟩ ⟨ha', _⟩
      exact haa' (ha.symm.trans ha')
  rw [Fin.sum_univ_three] at hd
  simpa only [dCount, cCount, add_assoc] using hd

private lemma sum_tCount_c (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (a b : Fin 3) :
    tCount C i j k a b 0 + tCount C i j k a b 1 + tCount C i j k a b 2 = dCount C i j a b := by
  have ht : ∑ c : Fin 3, (C.filter fun w => w i = a ∧ w j = b ∧ w k = c).card =
      (C.filter fun w => w i = a ∧ w j = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro c _ c' _ hcc'
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ ⟨_, _, hc⟩ ⟨_, _, hc'⟩
      exact hcc' (hc.symm.trans hc')
  rw [Fin.sum_univ_three] at ht
  simpa only [tCount, dCount, add_assoc] using ht

private lemma sum_tCount_a (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (b c : Fin 3) :
    tCount C i j k 0 b c + tCount C i j k 1 b c + tCount C i j k 2 b c = dCount C j k b c := by
  have ht : ∑ a : Fin 3, (C.filter fun w => w i = a ∧ w j = b ∧ w k = c).card =
      (C.filter fun w => w j = b ∧ w k = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro a _ a' _ haa'
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ ⟨ha, _⟩ ⟨ha', _⟩
      exact haa' (ha.symm.trans ha')
  rw [Fin.sum_univ_three] at ht
  simpa only [tCount, dCount, add_assoc] using ht

private lemma sum_tCount_b (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (a c : Fin 3) :
    tCount C i j k a 0 c + tCount C i j k a 1 c + tCount C i j k a 2 c = dCount C i k a c := by
  have ht : ∑ b : Fin 3, (C.filter fun w => w i = a ∧ w j = b ∧ w k = c).card =
      (C.filter fun w => w i = a ∧ w k = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro b _ b' _ hbb'
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro w _ ⟨_, hb, _⟩ ⟨_, hb', _⟩
      exact hbb' (hb.symm.trans hb')
  rw [Fin.sum_univ_three] at ht
  simpa only [tCount, dCount, add_assoc] using ht

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma eight_le_cCount (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    (hcard : C.card ≤ 26) (i : Fin 5) (a : Fin 3) : 8 ≤ cCount C i a := by
  have h1 := bound1 C hcov i a
  have h7 : 7 ≤ cCount C i a := by omega
  by_contra hlt
  have ha7 : cCount C i a = 7 := by omega
  let j : Fin 5 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hb0 := bound1 C hcov j 0
  have hb1 := bound1 C hcov j 1
  have hb2 := bound1 C hcov j 2
  have hsumj := sum_cCount C j
  have hd0 := bound2 C hcov hij a 0
  have hd1 := bound2 C hcov hij a 1
  have hd2 := bound2 C hcov hij a 2
  have hrow := sum_dCount_row C i j a
  omega

private abbrev Triple3 := ℕ × ℕ × ℕ

private abbrev Mat3 := Triple3 × Triple3 × Triple3

private def mAt (m : Mat3) (a b : Fin 3) : ℕ :=
  let r := match a with | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2
  match b with | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2

private def tAt (t : Triple3) (a : Fin 3) : ℕ :=
  match a with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2

private def row8 : List Triple3 :=
  [(2,2,4),(2,3,3),(2,4,2),(3,2,3),(3,3,2),(4,2,2)]

private def row9 : List Triple3 :=
  [(2,2,5),(2,3,4),(2,4,3),(2,5,2),(3,2,4),(3,3,3),(3,4,2),(4,2,3),(4,3,2),(5,2,2)]

private theorem row8_complete :
    ∀ x ∈ ([2,3,4] : List ℕ), ∀ y ∈ ([2,3,4] : List ℕ), ∀ z ∈ ([2,3,4] : List ℕ),
      x + y + z = 8 → (x, y, z) ∈ row8 := by decide

private lemma mem_row8 {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : x + y + z = 8) :
    (x, y, z) ∈ row8 := by
  have hx' : x ∈ ([2,3,4] : List ℕ) := by simp; omega
  have hy' : y ∈ ([2,3,4] : List ℕ) := by simp; omega
  have hz' : z ∈ ([2,3,4] : List ℕ) := by simp; omega
  exact row8_complete x hx' y hy' z hz' hs

private theorem row9_complete :
    ∀ x ∈ ([2,3,4,5] : List ℕ), ∀ y ∈ ([2,3,4,5] : List ℕ), ∀ z ∈ ([2,3,4,5] : List ℕ),
      x + y + z = 9 → (x, y, z) ∈ row9 := by decide

private lemma mem_row9 {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : x + y + z = 9) :
    (x, y, z) ∈ row9 := by
  have hx' : x ∈ ([2,3,4,5] : List ℕ) := by simp; omega
  have hy' : y ∈ ([2,3,4,5] : List ℕ) := by simp; omega
  have hz' : z ∈ ([2,3,4,5] : List ℕ) := by simp; omega
  exact row9_complete x hx' y hy' z hz' hs

private def genMats (r c : Triple3) : List Mat3 :=
  let r1s := if r.2.1 = 8 then row8 else row9
  row8.flatMap fun a0 =>
    r1s.filterMap fun a1 =>
      if a0.1 + a1.1 ≤ c.1 ∧ a0.2.1 + a1.2.1 ≤ c.2.1 ∧ a0.2.2 + a1.2.2 ≤ c.2.2 then
        let a2 : Triple3 := (c.1 - a0.1 - a1.1, c.2.1 - a0.2.1 - a1.2.1, c.2.2 - a0.2.2 - a1.2.2)
        let m : Mat3 := (a0, a1, a2)
        if decide (∀ a b : Fin 3, 27 ≤ 5 * mAt m a b + tAt r a + tAt c b) then some m else none
      else none

private def lbAt (m01 m12 m02 : Mat3) (a b c : Fin 3) : ℕ :=
  (10 - mAt m01 a b - mAt m12 b c - mAt m02 a c) / 2

private def lbOK (m01 m12 m02 : Mat3) : Bool :=
  decide (∀ x y : Fin 3,
    lbAt m01 m12 m02 x y 0 + lbAt m01 m12 m02 x y 1 + lbAt m01 m12 m02 x y 2 ≤ mAt m01 x y ∧
    lbAt m01 m12 m02 0 x y + lbAt m01 m12 m02 1 x y + lbAt m01 m12 m02 2 x y ≤ mAt m12 x y ∧
    lbAt m01 m12 m02 x 0 y + lbAt m01 m12 m02 x 1 y + lbAt m01 m12 m02 x 2 y ≤ mAt m02 x y)

private def rem01At (m01 m12 m02 : Mat3) (a b : Fin 3) : ℕ :=
  mAt m01 a b - (lbAt m01 m12 m02 a b 0 + lbAt m01 m12 m02 a b 1 + lbAt m01 m12 m02 a b 2)

private def rem12At (m01 m12 m02 : Mat3) (b c : Fin 3) : ℕ :=
  mAt m12 b c - (lbAt m01 m12 m02 0 b c + lbAt m01 m12 m02 1 b c + lbAt m01 m12 m02 2 b c)

private def maxForcedT (m01 m12 m02 : Mat3) (a b c : Fin 3) : ℕ :=
  let sumA : ℕ := ∑ a2 : Fin 3, if a2 = a then 0 else lbAt m01 m12 m02 a2 b c + rem01At m01 m12 m02 a2 b
  let sumC : ℕ := ∑ c2 : Fin 3, if c2 = c then 0 else lbAt m01 m12 m02 a b c2 + rem12At m01 m12 m02 b c2
  let sumB : ℕ := ∑ b2 : Fin 3, if b2 = b then 0 else lbAt m01 m12 m02 a b2 c + rem01At m01 m12 m02 a b2
  max (mAt m12 b c - sumA) (max (mAt m01 a b - sumC) (mAt m02 a c - sumB))

private def bigCell (m01 : Mat3) : Option (Fin 3 × Fin 3) :=
  ([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)] : List (Fin 3 × Fin 3)).find?
    fun p => 5 ≤ mAt m01 p.1 p.2

private def checkTriples (triples : List Triple3) : Bool :=
  triples.all fun t0 =>
    triples.all fun t1 =>
      (genMats t0 t1).all fun m01 =>
        triples.all fun t2 =>
          (genMats t1 t2).all fun m12 =>
            (genMats t0 t2).all fun m02 =>
              if lbOK m01 m12 m02 then
                match bigCell m01 with
                | none => false
                | some (a, b) => decide (5 ≤ mAt m01 a b ∧ ∃ c : Fin 3, 5 ≤ maxForcedT m01 m12 m02 a b c)
              else true

private theorem check25_ok : checkTriples [(8,8,9)] = true := by decide

private theorem check26_ok : checkTriples [(8,8,10), (8,9,9)] = true := by decide

private lemma dCount_mem_genMats (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    (hcard : C.card = 25 ∨ C.card = 26)
    (hsorted : ∀ i : Fin 5, cCount C i 0 ≤ cCount C i 1 ∧ cCount C i 1 ≤ cCount C i 2)
    (h8 : ∀ i : Fin 5, ∀ a : Fin 3, 8 ≤ cCount C i a)
    {i j : Fin 5} (hij : i ≠ j) :
    ((dCount C i j 0 0, dCount C i j 0 1, dCount C i j 0 2),
     (dCount C i j 1 0, dCount C i j 1 1, dCount C i j 1 2),
     (dCount C i j 2 0, dCount C i j 2 1, dCount C i j 2 2)) ∈
      genMats (cCount C i 0, cCount C i 1, cCount C i 2)
              (cCount C j 0, cCount C j 1, cCount C j 2) := by
  have hsi := sum_cCount C i
  have hsj := sum_cCount C j
  have hi0 := hsorted i
  have hj0 := hsorted j
  have hi80 := h8 i 0
  have hi81 := h8 i 1
  have hi82 := h8 i 2
  have hj80 := h8 j 0
  have hj81 := h8 j 1
  have hj82 := h8 j 2
  have hbound : ∀ a b : Fin 3, 27 ≤ 5 * dCount C i j a b + cCount C i a + cCount C j b :=
    fun a b => bound2 C hcov hij a b
  have hd2 : ∀ a b : Fin 3, 2 ≤ dCount C i j a b := by
    intro a b
    have h := hbound a b
    have ha_le : cCount C i a ≤ 10 := by rcases fin3_cases a with rfl | rfl | rfl <;> omega
    have hb_le : cCount C j b ≤ 10 := by rcases fin3_cases b with rfl | rfl | rfl <;> omega
    omega
  have hr0 : dCount C i j 0 0 + dCount C i j 0 1 + dCount C i j 0 2 = 8 := by
    have := sum_dCount_row C i j 0
    omega
  have hrow0 : (dCount C i j 0 0, dCount C i j 0 1, dCount C i j 0 2) ∈ row8 :=
    mem_row8 (hd2 0 0) (hd2 0 1) (hd2 0 2) hr0
  have hr1 : dCount C i j 1 0 + dCount C i j 1 1 + dCount C i j 1 2 = cCount C i 1 :=
    sum_dCount_row C i j 1
  have hrow1 : (dCount C i j 1 0, dCount C i j 1 1, dCount C i j 1 2) ∈
      if cCount C i 1 = 8 then row8 else row9 := by
    split_ifs with h18
    · exact mem_row8 (hd2 1 0) (hd2 1 1) (hd2 1 2) (by omega)
    · exact mem_row9 (hd2 1 0) (hd2 1 1) (hd2 1 2) (by omega)
  have hc0 := sum_dCount_col C i j 0
  have hc1 := sum_dCount_col C i j 1
  have hc2 := sum_dCount_col C i j 2
  unfold genMats
  rw [List.mem_flatMap]
  refine ⟨_, hrow0, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨_, hrow1, ?_⟩
  dsimp only
  rw [if_pos ⟨by omega, by omega, by omega⟩]
  have ha2eq : (cCount C j 0 - dCount C i j 0 0 - dCount C i j 1 0,
      cCount C j 1 - dCount C i j 0 1 - dCount C i j 1 1,
      cCount C j 2 - dCount C i j 0 2 - dCount C i j 1 2) =
      (dCount C i j 2 0, dCount C i j 2 1, dCount C i j 2 2) := by
    ext <;> dsimp only <;> omega
  rw [ha2eq]
  have hdec : decide (∀ a b : Fin 3,
      27 ≤ 5 * mAt ((dCount C i j 0 0, dCount C i j 0 1, dCount C i j 0 2),
        (dCount C i j 1 0, dCount C i j 1 1, dCount C i j 1 2),
        (dCount C i j 2 0, dCount C i j 2 1, dCount C i j 2 2)) a b +
        tAt (cCount C i 0, cCount C i 1, cCount C i 2) a +
        tAt (cCount C j 0, cCount C j 1, cCount C j 2) b) = true := by
    rw [decide_eq_true_eq]
    intro a b
    have hma : mAt ((dCount C i j 0 0, dCount C i j 0 1, dCount C i j 0 2),
        (dCount C i j 1 0, dCount C i j 1 1, dCount C i j 1 2),
        (dCount C i j 2 0, dCount C i j 2 1, dCount C i j 2 2)) a b = dCount C i j a b := by
      fin_cases a <;> fin_cases b <;> rfl
    have hta : tAt (cCount C i 0, cCount C i 1, cCount C i 2) a = cCount C i a := by
      fin_cases a <;> rfl
    have htb : tAt (cCount C j 0, cCount C j 1, cCount C j 2) b = cCount C j b := by
      fin_cases b <;> rfl
    rw [hma, hta, htb]
    exact hbound a b
  rw [hdec]
  rfl

private def dMat (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) : Mat3 :=
  ((dCount C i j 0 0, dCount C i j 0 1, dCount C i j 0 2),
   (dCount C i j 1 0, dCount C i j 1 1, dCount C i j 1 2),
   (dCount C i j 2 0, dCount C i j 2 1, dCount C i j 2 2))

private lemma mAt_dMat (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (a b : Fin 3) :
    mAt (dMat C i j) a b = dCount C i j a b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma tCount_ge_lbAt (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : Fin 3) :
    lbAt (dMat C i j) (dMat C j k) (dMat C i k) a b c ≤ tCount C i j k a b c := by
  have hb := bound3 C hcov hij hik hjk a b c
  unfold lbAt
  rw [mAt_dMat, mAt_dMat, mAt_dMat]
  omega

private lemma lbOK_dMat (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    lbOK (dMat C i j) (dMat C j k) (dMat C i k) = true := by
  unfold lbOK
  rw [decide_eq_true_eq]
  intro x y
  have ht := fun a b c => tCount_ge_lbAt C hcov hij hik hjk a b c
  have s1 := sum_tCount_c C i j k x y
  have s2 := sum_tCount_a C i j k x y
  have s3 := sum_tCount_b C i j k x y
  rw [mAt_dMat, mAt_dMat, mAt_dMat]
  refine ⟨?_, ?_, ?_⟩
  · have := ht x y 0; have := ht x y 1; have := ht x y 2; omega
  · have := ht 0 x y; have := ht 1 x y; have := ht 2 x y; omega
  · have := ht x 0 y; have := ht x 1 y; have := ht x 2 y; omega

private lemma maxForcedT_le_tCount (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : Fin 3) :
    maxForcedT (dMat C i j) (dMat C j k) (dMat C i k) a b c ≤ tCount C i j k a b c := by
  have ht := fun u v w => tCount_ge_lbAt C hcov hij hik hjk u v w
  have rem01_le : ∀ a' b', tCount C i j k a' b' c - lbAt (dMat C i j) (dMat C j k) (dMat C i k) a' b' c ≤
      rem01At (dMat C i j) (dMat C j k) (dMat C i k) a' b' := by
    intro a' b'
    unfold rem01At
    rw [mAt_dMat]
    have := sum_tCount_c C i j k a' b'
    have h0 := ht a' b' 0
    have h1 := ht a' b' 1
    have h2 := ht a' b' 2
    rcases fin3_cases c with rfl | rfl | rfl <;> omega
  have rem12_le : ∀ b' c', tCount C i j k a b' c' - lbAt (dMat C i j) (dMat C j k) (dMat C i k) a b' c' ≤
      rem12At (dMat C i j) (dMat C j k) (dMat C i k) b' c' := by
    intro b' c'
    unfold rem12At
    rw [mAt_dMat]
    have := sum_tCount_a C i j k b' c'
    have h0 := ht 0 b' c'
    have h1 := ht 1 b' c'
    have h2 := ht 2 b' c'
    rcases fin3_cases a with rfl | rfl | rfl <;> omega
  have hA : mAt (dMat C j k) b c -
      (∑ a2 : Fin 3, if a2 = a then 0 else lbAt (dMat C i j) (dMat C j k) (dMat C i k) a2 b c +
        rem01At (dMat C i j) (dMat C j k) (dMat C i k) a2 b) ≤ tCount C i j k a b c := by
    rw [mAt_dMat, Fin.sum_univ_three, ← sum_tCount_a C i j k b c]
    have r0 := rem01_le 0 b; have r1 := rem01_le 1 b; have r2 := rem01_le 2 b
    have l0 := ht 0 b c; have l1 := ht 1 b c; have l2 := ht 2 b c
    rcases fin3_cases a with rfl | rfl | rfl <;> simp <;> omega
  have hC : mAt (dMat C i j) a b -
      (∑ c2 : Fin 3, if c2 = c then 0 else lbAt (dMat C i j) (dMat C j k) (dMat C i k) a b c2 +
        rem12At (dMat C i j) (dMat C j k) (dMat C i k) b c2) ≤ tCount C i j k a b c := by
    rw [mAt_dMat, Fin.sum_univ_three, ← sum_tCount_c C i j k a b]
    have r0 := rem12_le b 0; have r1 := rem12_le b 1; have r2 := rem12_le b 2
    have l0 := ht a b 0; have l1 := ht a b 1; have l2 := ht a b 2
    rcases fin3_cases c with rfl | rfl | rfl <;> simp <;> omega
  have hB : mAt (dMat C i k) a c -
      (∑ b2 : Fin 3, if b2 = b then 0 else lbAt (dMat C i j) (dMat C j k) (dMat C i k) a b2 c +
        rem01At (dMat C i j) (dMat C j k) (dMat C i k) a b2) ≤ tCount C i j k a b c := by
    rw [mAt_dMat, Fin.sum_univ_three, ← sum_tCount_b C i j k a c]
    have r0 := rem01_le a 0; have r1 := rem01_le a 1; have r2 := rem01_le a 2
    have l0 := ht a 0 c; have l1 := ht a 1 c; have l2 := ht a 2 c
    rcases fin3_cases b with rfl | rfl | rfl <;> simp <;> omega
  exact max_le hA (max_le hC hB)

private lemma sort_perm_exists (f : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  have e12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have e12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have e12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have e01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have e01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have e01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have e02_0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have e02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have e02_2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨1, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · exact ⟨Equiv.swap 1 2,
          by simp only [e12_0, e12_1]; omega,
          by simp only [e12_1, e12_2]; omega⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2,
          by simp only [Equiv.Perm.mul_apply, e02_0, e02_1, e01_1, e01_2]; omega,
          by simp only [Equiv.Perm.mul_apply, e02_1, e02_2, e01_0, e01_1]; omega⟩
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨Equiv.swap 0 1,
        by simp only [e01_0, e01_1]; omega,
        by simp only [e01_1, e01_2]; omega⟩
    · by_cases h12 : f 1 ≤ f 2
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1,
          by simp only [Equiv.Perm.mul_apply, e01_0, e01_1, e02_0, e02_1]; omega,
          by simp only [Equiv.Perm.mul_apply, e01_1, e01_2, e02_0, e02_2]; omega⟩
      · exact ⟨Equiv.swap 0 2,
          by simp only [e02_0, e02_1]; omega,
          by simp only [e02_1, e02_2]; omega⟩

theorem kamps_van_lint (C : Finset (Fin 5 → Fin 3)) (hcov : IsCoveringCode 5 C)
    (hcard : C.card ≤ 26) : False := by
  have hσ : ∀ i : Fin 5, ∃ σ : Equiv.Perm (Fin 3),
      cCount C i (σ 0) ≤ cCount C i (σ 1) ∧ cCount C i (σ 1) ≤ cCount C i (σ 2) :=
    fun i => sort_perm_exists (cCount C i)
  choose σ hσ_sorted using hσ
  let e : (Fin 5 → Fin 3) ≃ (Fin 5 → Fin 3) :=
    Equiv.piCongrRight fun i => (σ i).symm
  let C' : Finset (Fin 5 → Fin 3) := C.map e.toEmbedding
  have hcard' : C'.card ≤ 26 := by simpa [C'] using hcard
  have hcov' : IsCoveringCode 5 C' := by
    intro x
    obtain ⟨w, hwC, hxw⟩ := hcov (e.symm x)
    refine ⟨e w, Finset.mem_map.mpr ⟨w, hwC, rfl⟩, ?_⟩
    have hdist : hammingDist x (e w) = hammingDist (e.symm x) w := by
      unfold hammingDist
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      have h1 : e.symm x i = σ i (x i) := rfl
      have h2 : e w i = (σ i).symm (w i) := rfl
      have hiff : x i = e w i ↔ e.symm x i = w i := by
        rw [h1, h2, Equiv.eq_symm_apply]
      exact ⟨fun h h' => h (hiff.mpr h'), fun h h' => h (hiff.mp h')⟩
    rw [hdist]
    exact hxw
  have h8 : ∀ i : Fin 5, ∀ a : Fin 3, 8 ≤ cCount C' i a :=
    fun i a => eight_le_cCount C' hcov' hcard' i a
  have hsorted : ∀ i : Fin 5, cCount C' i 0 ≤ cCount C' i 1 ∧ cCount C' i 1 ≤ cCount C' i 2 := by
    intro i
    have hceq : ∀ a : Fin 3, cCount C' i a = cCount C i (σ i a) := by
      intro a
      unfold cCount C'
      rw [Finset.filter_map]
      rw [Finset.card_map]
      congr 1
      ext w
      simp [e, Equiv.piCongrRight, Equiv.symm_apply_eq]
    rw [hceq 0, hceq 1, hceq 2]
    exact hσ_sorted i
  have hc_ge24 : 24 ≤ C'.card := by
    have hs := sum_cCount C' 0
    have := h8 0 0; have := h8 0 1; have := h8 0 2
    omega
  have hc_cases : C'.card = 24 ∨ C'.card = 25 ∨ C'.card = 26 := by omega
  rcases hc_cases with h24 | h25_26
  · have h8eq : ∀ i : Fin 5, ∀ a : Fin 3, cCount C' i a = 8 := by
      intro i a
      have hs := sum_cCount C' i
      have := h8 i 0; have := h8 i 1; have := h8 i 2
      fin_cases a
      · change cCount C' i 0 = 8; omega
      · change cCount C' i 1 = 8; omega
      · change cCount C' i 2 = 8; omega
    have hb0 := bound2 C' hcov' (by decide : (0 : Fin 5) ≠ 1) 0 0
    have hb1 := bound2 C' hcov' (by decide : (0 : Fin 5) ≠ 1) 0 1
    have hb2 := bound2 C' hcov' (by decide : (0 : Fin 5) ≠ 1) 0 2
    have hrow := sum_dCount_row C' 0 1 0
    simp only [h8eq] at hb0 hb1 hb2 hrow
    omega
  · let triples : List Triple3 := if C'.card = 25 then [(8,8,9)] else [(8,8,10), (8,9,9)]
    have htrip_mem : ∀ i : Fin 5, (cCount C' i 0, cCount C' i 1, cCount C' i 2) ∈ triples := by
      intro i
      have hs := sum_cCount C' i
      have hsrt := hsorted i
      have := h8 i 0; have := h8 i 1; have := h8 i 2
      rcases h25_26 with h25 | h26
      · have h0 : cCount C' i 0 = 8 := by omega
        have h1 : cCount C' i 1 = 8 := by omega
        have h2 : cCount C' i 2 = 9 := by omega
        dsimp only [triples]
        rw [if_pos h25, h0, h1, h2]
        exact List.mem_singleton.mpr rfl
      · have hne : C'.card ≠ 25 := by omega
        dsimp only [triples]
        rw [if_neg hne]
        by_cases h09 : cCount C' i 1 = 9
        · have h0 : cCount C' i 0 = 8 := by omega
          have h2 : cCount C' i 2 = 9 := by omega
          rw [h0, h09, h2]
          exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
        · have h0 : cCount C' i 0 = 8 := by omega
          have h1 : cCount C' i 1 = 8 := by omega
          have h2 : cCount C' i 2 = 10 := by omega
          rw [h0, h1, h2]
          exact List.mem_cons.mpr (Or.inl rfl)
    have hcheck : checkTriples triples = true := by
      rcases h25_26 with h25 | h26
      · simpa [triples, h25] using check25_ok
      · have hne : C'.card ≠ 25 := by omega
        simpa [triples, hne] using check26_ok
    have hcheck_prop : ∀ t0 ∈ triples, ∀ t1 ∈ triples, ∀ m01 ∈ genMats t0 t1,
        ∀ t2 ∈ triples, ∀ m12 ∈ genMats t1 t2, ∀ m02 ∈ genMats t0 t2,
        lbOK m01 m12 m02 = true →
        ∃ a b : Fin 3, bigCell m01 = some (a, b) ∧ 5 ≤ mAt m01 a b ∧
          ∃ c : Fin 3, 5 ≤ maxForcedT m01 m12 m02 a b c := by
      unfold checkTriples at hcheck
      simp only [List.all_eq_true] at hcheck
      intro t0 ht0 t1 ht1 m01 hm01 t2 ht2 m12 hm12 m02 hm02 hlb
      have hh := hcheck t0 ht0 t1 ht1 m01 hm01 t2 ht2 m12 hm12 m02 hm02
      rw [if_pos hlb] at hh
      cases hbig : bigCell m01 with
      | none => rw [hbig] at hh; simp at hh
      | some p =>
        rw [hbig] at hh
        simp only [decide_eq_true_eq] at hh
        exact ⟨p.1, p.2, rfl, hh.1, hh.2⟩
    have hm01 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (0 : Fin 5) ≠ 1)
    have hm12 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (1 : Fin 5) ≠ 2)
    have hm02 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (0 : Fin 5) ≠ 2)
    have hlb2 := lbOK_dMat C' hcov' (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2)
    obtain ⟨a, b, hbig, h5d, c2, hfc2⟩ :=
      hcheck_prop _ (htrip_mem 0) _ (htrip_mem 1) _ hm01 _ (htrip_mem 2) _ hm12 _ hm02 hlb2
    have hm13 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (1 : Fin 5) ≠ 3)
    have hm03 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (0 : Fin 5) ≠ 3)
    have hlb3 := lbOK_dMat C' hcov' (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 3)
    obtain ⟨a3, b3, hbig3, _, c3, hfc3⟩ :=
      hcheck_prop _ (htrip_mem 0) _ (htrip_mem 1) _ hm01 _ (htrip_mem 3) _ hm13 _ hm03 hlb3
    have hm14 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (1 : Fin 5) ≠ 4)
    have hm04 := dCount_mem_genMats C' hcov' h25_26 hsorted h8 (by decide : (0 : Fin 5) ≠ 4)
    have hlb4 := lbOK_dMat C' hcov' (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 4) (by decide : (1 : Fin 5) ≠ 4)
    obtain ⟨a4, b4, hbig4, _, c4, hfc4⟩ :=
      hcheck_prop _ (htrip_mem 0) _ (htrip_mem 1) _ hm01 _ (htrip_mem 4) _ hm14 _ hm04 hlb4
    have heq3 : a3 = a ∧ b3 = b := by
      have : (a3, b3) = (a, b) := Option.some.inj (hbig3.symm.trans hbig)
      exact Prod.mk.inj this
    have heq4 : a4 = a ∧ b4 = b := by
      have : (a4, b4) = (a, b) := Option.some.inj (hbig4.symm.trans hbig)
      exact Prod.mk.inj this
    rw [heq3.1, heq3.2] at hfc3
    rw [heq4.1, heq4.2] at hfc4
    have ht2 : 5 ≤ tCount C' 0 1 2 a b c2 :=
      hfc2.trans (maxForcedT_le_tCount C' hcov' (by decide) (by decide) (by decide) a b c2)
    have ht3 : 5 ≤ tCount C' 0 1 3 a b c3 :=
      hfc3.trans (maxForcedT_le_tCount C' hcov' (by decide) (by decide) (by decide) a b c3)
    have ht4 : 5 ≤ tCount C' 0 1 4 a b c4 :=
      hfc4.trans (maxForcedT_le_tCount C' hcov' (by decide) (by decide) (by decide) a b c4)
    have hd_le6 : dCount C' 0 1 a b ≤ 6 := by
      have hsr := sum_dCount_row C' 0 1 a
      have h0 := bound2 C' hcov' (by decide : (0 : Fin 5) ≠ 1) a 0
      have h1 := bound2 C' hcov' (by decide : (0 : Fin 5) ≠ 1) a 1
      have h2 := bound2 C' hcov' (by decide : (0 : Fin 5) ≠ 1) a 2
      have ha_le : cCount C' 0 a ≤ 10 := by
        have := sum_cCount C' 0; have := h8 0 0; have := h8 0 1; have := h8 0 2
        fin_cases a
        · change cCount C' 0 0 ≤ 10; omega
        · change cCount C' 0 1 ≤ 10; omega
        · change cCount C' 0 2 ≤ 10; omega
      have hb0_le : cCount C' 1 0 ≤ 10 := by
        have := sum_cCount C' 1; have := h8 1 0; have := h8 1 1; have := h8 1 2; omega
      have hb1_le : cCount C' 1 1 ≤ 10 := by
        have := sum_cCount C' 1; have := h8 1 0; have := h8 1 1; have := h8 1 2; omega
      have hb2_le : cCount C' 1 2 ≤ 10 := by
        have := sum_cCount C' 1; have := h8 1 0; have := h8 1 1; have := h8 1 2; omega
      fin_cases b
      · change dCount C' 0 1 a 0 ≤ 6; omega
      · change dCount C' 0 1 a 1 ≤ 6; omega
      · change dCount C' 0 1 a 2 ≤ 6; omega
    let S := C'.filter fun w => w 0 = a ∧ w 1 = b
    let S2 := S.filter fun w => w 2 = c2
    let S3 := S.filter fun w => w 3 = c3
    let S4 := S.filter fun w => w 4 = c4
    have hS2_eq : S2.card = tCount C' 0 1 2 a b c2 := by
      congr 1; ext w; simp [S, S2]; tauto
    have hS3_eq : S3.card = tCount C' 0 1 3 a b c3 := by
      congr 1; ext w; simp [S, S3]; tauto
    have hS4_eq : S4.card = tCount C' 0 1 4 a b c4 := by
      congr 1; ext w; simp [S, S4]; tauto
    have hS_le : S.card ≤ 6 := hd_le6
    have h_inter1 : (S2 ∩ S3).card + S.card ≥ S2.card + S3.card := by
      have hu := Finset.card_union_add_card_inter S2 S3
      have hsub : S2 ∪ S3 ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub
      omega
    have h_inter2 : ((S2 ∩ S3) ∩ S4).card + S.card ≥ (S2 ∩ S3).card + S4.card := by
      have hu := Finset.card_union_add_card_inter (S2 ∩ S3) S4
      have hsub : (S2 ∩ S3) ∪ S4 ⊆ S :=
        Finset.union_subset (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub
      omega
    have h2ge : 2 ≤ ((S2 ∩ S3) ∩ S4).card := by omega
    let x0 : Fin 5 → Fin 3 := fun l =>
      match l with | 0 => a | 1 => b | 2 => c2 | 3 => c3 | 4 => c4
    have hsub_x0 : (S2 ∩ S3) ∩ S4 ⊆ {x0} := by
      intro w hw
      simp only [Finset.mem_inter, Finset.mem_filter, S, S2, S3, S4, Finset.mem_singleton] at hw ⊢
      ext l
      fin_cases l <;> simp [x0, hw]
    have hle1 : ((S2 ∩ S3) ∩ S4).card ≤ 1 :=
      (Finset.card_le_card hsub_x0).trans (Finset.card_singleton x0).le
    omega

end On01A004044

theorem OMA.solution : OMA.R_oeis_a004044_R1_H2_R1.H1 := by
  intro C hcov _ _ _ _ _ hle _ _
  exact False.elim (On01A004044.kamps_van_lint C hcov hle)
