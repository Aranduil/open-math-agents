import OMAReductions.R_arxiv_2610_22151_R3

-- Credit: @GusEllerm

namespace OMA.P_arxiv_2610_22151_R3_H2

open Finset
open OMA.S_arxiv_2610_22151
open private Rows Boxes Tabloid isPartition polytabloid specht energy minEigenvalue
  from OMAStatements.S_arxiv_2610_22151

private def InDiag (σ : ℕ → ℕ) (N : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < N ∧ p.2 < σ p.1

private lemma exists_young_matching (N : ℕ) :
    ∀ (m : ℕ) (σ : ℕ → ℕ),
      (∀ i j, i ≤ j → j < N → σ j ≤ σ i) →
      2 * m ≤ ∑ i ∈ range N, σ i →
      m + ((range N).filter (fun i => 0 < σ i)).card ≤ ∑ i ∈ range N, σ i →
      ∃ L : List ((ℕ × ℕ) × (ℕ × ℕ)),
        L.length = m ∧
        (∀ p ∈ L, InDiag σ N p.1 ∧ InDiag σ N p.2 ∧ p.1.2 < p.2.2 ∧ p.2.1 ≤ p.1.1) ∧
        (L.flatMap fun p => [p.1, p.2]).Nodup := by
  intro m
  induction m with
  | zero =>
    intro σ _ _ _
    exact ⟨[], rfl, by simp, by simp⟩
  | succ m ih =>
    intro σ hanti h2m hcol
    set Rpos := (range N).filter (fun i => 0 < σ i) with hRpos_def
    have hRpos_ne : Rpos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ i ∈ range N, σ i = 0 := by
        intro i hi
        by_contra hne
        have : i ∈ Rpos := mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hne⟩
        rw [hempty] at this
        exact notMem_empty i this
      rw [sum_eq_zero hzero] at h2m
      omega
    let rmax := Rpos.max' hRpos_ne
    have hrmax_mem : rmax ∈ Rpos := max'_mem Rpos hRpos_ne
    have hrmax_lt : rmax < N := mem_range.mp (mem_filter.mp hrmax_mem).1
    have hrmax_pos : 0 < σ rmax := (mem_filter.mp hrmax_mem).2
    have hgt_zero : ∀ j, rmax < j → j < N → σ j = 0 := by
      intro j hj1 hj2
      by_contra hne
      have hjmem : j ∈ Rpos := mem_filter.mpr ⟨mem_range.mpr hj2, Nat.pos_of_ne_zero hne⟩
      have := le_max' Rpos j hjmem
      omega
    by_cases h2 : 2 ≤ σ rmax
    · let a : ℕ × ℕ := (rmax, σ rmax - 2)
      let b : ℕ × ℕ := (rmax, σ rmax - 1)
      let σ' : ℕ → ℕ := Function.update σ rmax (σ rmax - 2)
      have hanti' : ∀ i j, i ≤ j → j < N → σ' j ≤ σ' i := by
        intro i j hij hj
        dsimp only [σ']
        by_cases hjr : j = rmax
        · subst hjr
          rw [Function.update_self]
          by_cases hir : i = rmax
          · subst hir; rw [Function.update_self]
          · rw [Function.update_of_ne hir]
            have := hanti i rmax hij hrmax_lt
            omega
        · rw [Function.update_of_ne hjr]
          by_cases hir : i = rmax
          · subst hir
            have h0 := hgt_zero j (by omega) hj
            omega
          · rw [Function.update_of_ne hir]
            exact hanti i j hij hj
      have hsum' : (∑ i ∈ range N, σ' i) + 2 = ∑ i ∈ range N, σ i := by
        have hrmax_r : rmax ∈ range N := mem_range.mpr hrmax_lt
        rw [← add_sum_erase _ _ hrmax_r, ← add_sum_erase _ _ hrmax_r]
        have hrest : ∑ i ∈ (range N).erase rmax, σ' i = ∑ i ∈ (range N).erase rmax, σ i :=
          sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _
        rw [hrest]
        dsimp only [σ']
        rw [Function.update_self]
        omega
      have h2m' : 2 * m ≤ ∑ i ∈ range N, σ' i := by omega
      have hcol' : m + ((range N).filter (fun i => 0 < σ' i)).card ≤ ∑ i ∈ range N, σ' i := by
        by_cases h3 : σ rmax = 2
        · have hR' : (range N).filter (fun i => 0 < σ' i) = Rpos.erase rmax := by
            ext i
            simp only [mem_filter, mem_erase, Rpos, σ']
            by_cases hir : i = rmax
            · subst hir; simp [h3]
            · simp [hir]
          rw [hR', card_erase_of_mem hrmax_mem]
          have hcard_pos : 1 ≤ Rpos.card := card_pos.mpr hRpos_ne
          omega
        · have hge3 : 3 ≤ σ rmax := by omega
          have hR' : (range N).filter (fun i => 0 < σ' i) = Rpos := by
            ext i
            simp only [mem_filter, Rpos, σ']
            by_cases hir : i = rmax
            · subst hir; simp; omega
            · simp [Function.update_of_ne hir]
          rw [hR']
          have h3r : 3 * Rpos.card ≤ ∑ i ∈ range N, σ i := by
            calc 3 * Rpos.card = ∑ _i ∈ Rpos, 3 := by simp [mul_comm]
              _ ≤ ∑ i ∈ Rpos, σ i := by
                refine sum_le_sum fun i hi => ?_
                have hle : i ≤ rmax := le_max' Rpos i hi
                have := hanti i rmax hle hrmax_lt
                omega
              _ ≤ ∑ i ∈ range N, σ i := sum_le_sum_of_subset (filter_subset _ _)
          have hcard_pos : 1 ≤ Rpos.card := card_pos.mpr hRpos_ne
          omega
      obtain ⟨L', hlen', hdiag', hnodup'⟩ := ih σ' hanti' h2m' hcol'
      have hsub : ∀ p, InDiag σ' N p → InDiag σ N p ∧ p ≠ a ∧ p ≠ b := by
        intro p ⟨hp1, hp2⟩
        dsimp only [σ'] at hp2
        by_cases hpr : p.1 = rmax
        · rw [hpr, Function.update_self] at hp2
          refine ⟨⟨hp1, by rw [hpr]; omega⟩, ?_, ?_⟩
          · intro h; rw [h] at hp2; dsimp [a] at hp2; omega
          · intro h; rw [h] at hp2; dsimp [b] at hp2; omega
        · rw [Function.update_of_ne hpr] at hp2
          exact ⟨⟨hp1, hp2⟩, fun h => hpr (congrArg Prod.fst h), fun h => hpr (congrArg Prod.fst h)⟩
      refine ⟨(a, b) :: L', by simp [hlen'], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨⟨hrmax_lt, by dsimp [a]; omega⟩, ⟨hrmax_lt, by dsimp [b]; omega⟩,
            by dsimp [a, b]; omega, le_rfl⟩
        · have h := hdiag' p hp'
          exact ⟨(hsub p.1 h.1).1, (hsub p.2 h.2.1).1, h.2.2.1, h.2.2.2⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨?_, ?_, hnodup'⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with hab | hL
          · have := congrArg Prod.snd hab; dsimp [a, b] at this; omega
          · rw [List.mem_flatMap] at hL
            obtain ⟨q, hq, hqa⟩ := hL
            rcases List.mem_cons.mp hqa with ha | hqa2
            · exact (hsub _ (hdiag' q hq).1).2.1 ha.symm
            · rcases List.mem_cons.mp hqa2 with ha | hnil
              · exact (hsub _ (hdiag' q hq).2.1).2.1 ha.symm
              · exact (List.not_mem_nil hnil).elim
        · intro hL
          rw [List.mem_flatMap] at hL
          obtain ⟨q, hq, hqb⟩ := hL
          rcases List.mem_cons.mp hqb with hb | hqb2
          · exact (hsub _ (hdiag' q hq).1).2.2 hb.symm
          · rcases List.mem_cons.mp hqb2 with hb | hnil
            · exact (hsub _ (hdiag' q hq).2.1).2.2 hb.symm
            · exact (List.not_mem_nil hnil).elim
    · have hrmax_one : σ rmax = 1 := by omega
      set R2 := (range N).filter (fun i => 2 ≤ σ i) with hR2_def
      have hR2_ne : R2.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle1 : ∀ i ∈ Rpos, σ i ≤ 1 := by
          intro i hi
          by_contra hgt
          have : i ∈ R2 := mem_filter.mpr ⟨(mem_filter.mp hi).1, by omega⟩
          rw [hempty] at this
          exact notMem_empty i this
        have hsum_le : ∑ i ∈ range N, σ i ≤ Rpos.card := by
          calc ∑ i ∈ range N, σ i = ∑ i ∈ Rpos, σ i := by
                symm
                refine sum_subset (filter_subset _ _) fun i hi hni => ?_
                simp only [Rpos, mem_filter] at hni
                push Not at hni
                have := hni hi
                omega
            _ ≤ ∑ _i ∈ Rpos, 1 := sum_le_sum hle1
            _ = Rpos.card := by simp
        omega
      let rtop := R2.max' hR2_ne
      have hrtop_mem : rtop ∈ R2 := max'_mem R2 hR2_ne
      have hrtop_lt : rtop < N := mem_range.mp (mem_filter.mp hrtop_mem).1
      have hrtop_ge2 : 2 ≤ σ rtop := (mem_filter.mp hrtop_mem).2
      have hrtop_lt_rmax : rtop < rmax := by
        by_contra hle
        have := hanti rmax rtop (by omega) hrtop_lt
        omega
      have hmid_le1 : ∀ j, rtop < j → j < N → σ j ≤ 1 := by
        intro j hj1 hj2
        by_contra hgt
        have hjmem : j ∈ R2 := mem_filter.mpr ⟨mem_range.mpr hj2, by omega⟩
        have := le_max' R2 j hjmem
        omega
      let a : ℕ × ℕ := (rmax, 0)
      let b : ℕ × ℕ := (rtop, σ rtop - 1)
      let σ' : ℕ → ℕ := Function.update (Function.update σ rmax 0) rtop (σ rtop - 1)
      have hσ'_eq : ∀ i, σ' i = if i = rtop then σ rtop - 1 else if i = rmax then 0 else σ i := by
        intro i
        dsimp only [σ']
        by_cases h1 : i = rtop
        · subst h1; simp
        · rw [Function.update_of_ne h1, if_neg h1]
          by_cases h2' : i = rmax
          · subst h2'; simp
          · rw [Function.update_of_ne h2', if_neg h2']
      have hanti' : ∀ i j, i ≤ j → j < N → σ' j ≤ σ' i := by
        intro i j hij hj
        rw [hσ'_eq i, hσ'_eq j]
        by_cases hj1 : j = rtop
        · rw [if_pos hj1]
          by_cases hi1 : i = rtop
          · rw [if_pos hi1]
          · rw [if_neg hi1]
            rw [if_neg (by omega : i ≠ rmax)]
            have := hanti i rtop (by omega) hrtop_lt
            omega
        · rw [if_neg hj1]
          by_cases hj2 : j = rmax
          · rw [if_pos hj2]; exact Nat.zero_le _
          · rw [if_neg hj2]
            by_cases hi1 : i = rtop
            · rw [if_pos hi1]
              have := hmid_le1 j (by omega) hj
              omega
            · rw [if_neg hi1]
              by_cases hi2 : i = rmax
              · rw [if_pos hi2]
                have := hgt_zero j (by omega) hj
                omega
              · rw [if_neg hi2]
                exact hanti i j hij hj
      have hsum' : (∑ i ∈ range N, σ' i) + 2 = ∑ i ∈ range N, σ i := by
        have hrmax_r : rmax ∈ range N := mem_range.mpr hrmax_lt
        have hrtop_r : rtop ∈ (range N).erase rmax :=
          mem_erase.mpr ⟨by omega, mem_range.mpr hrtop_lt⟩
        rw [← add_sum_erase _ _ hrmax_r, ← add_sum_erase _ _ hrmax_r,
            ← add_sum_erase _ _ hrtop_r, ← add_sum_erase _ _ hrtop_r]
        have hrest : ∑ i ∈ ((range N).erase rmax).erase rtop, σ' i =
            ∑ i ∈ ((range N).erase rmax).erase rtop, σ i := by
          refine sum_congr rfl fun i hi => ?_
          rw [hσ'_eq i, if_neg (ne_of_mem_erase hi),
              if_neg (ne_of_mem_erase (mem_of_mem_erase hi))]
        rw [hrest, hσ'_eq rmax, hσ'_eq rtop]
        rw [if_neg (by omega), if_pos rfl, if_pos rfl]
        omega
      have h2m' : 2 * m ≤ ∑ i ∈ range N, σ' i := by omega
      have hcol' : m + ((range N).filter (fun i => 0 < σ' i)).card ≤ ∑ i ∈ range N, σ' i := by
        have hR' : (range N).filter (fun i => 0 < σ' i) = Rpos.erase rmax := by
          ext i
          simp only [mem_filter, mem_erase, Rpos, hσ'_eq]
          by_cases h1 : i = rtop
          · subst h1; simp; omega
          · by_cases h2' : i = rmax
            · subst h2'; simp [h1]
            · simp [h1, h2']
        rw [hR', card_erase_of_mem hrmax_mem]
        have hcard_pos : 1 ≤ Rpos.card := card_pos.mpr hRpos_ne
        omega
      obtain ⟨L', hlen', hdiag', hnodup'⟩ := ih σ' hanti' h2m' hcol'
      have hsub : ∀ p, InDiag σ' N p → InDiag σ N p ∧ p ≠ a ∧ p ≠ b := by
        intro p ⟨hp1, hp2⟩
        rw [hσ'_eq] at hp2
        by_cases h1 : p.1 = rtop
        · rw [if_pos h1] at hp2
          refine ⟨⟨hp1, by rw [h1]; omega⟩, fun h => by have := congrArg Prod.fst h; dsimp [a] at this; omega,
            fun h => by rw [h] at hp2; simp [b] at hp2⟩
        · rw [if_neg h1] at hp2
          by_cases h2' : p.1 = rmax
          · rw [if_pos h2'] at hp2; omega
          · rw [if_neg h2'] at hp2
            exact ⟨⟨hp1, hp2⟩, fun h => h2' (congrArg Prod.fst h), fun h => h1 (congrArg Prod.fst h)⟩
      refine ⟨(a, b) :: L', by simp [hlen'], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨⟨hrmax_lt, by dsimp [a]; omega⟩, ⟨hrtop_lt, by dsimp [b]; omega⟩,
            by dsimp [a, b]; omega, by dsimp [a, b]; omega⟩
        · have h := hdiag' p hp'
          exact ⟨(hsub p.1 h.1).1, (hsub p.2 h.2.1).1, h.2.2.1, h.2.2.2⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨?_, ?_, hnodup'⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with hab | hL
          · have := congrArg Prod.fst hab; dsimp [a, b] at this; omega
          · rw [List.mem_flatMap] at hL
            obtain ⟨q, hq, hqa⟩ := hL
            rcases List.mem_cons.mp hqa with ha | hqa2
            · exact (hsub _ (hdiag' q hq).1).2.1 ha.symm
            · rcases List.mem_cons.mp hqa2 with ha | hnil
              · exact (hsub _ (hdiag' q hq).2.1).2.1 ha.symm
              · exact (List.not_mem_nil hnil).elim
        · intro hL
          rw [List.mem_flatMap] at hL
          obtain ⟨q, hq, hqb⟩ := hL
          rcases List.mem_cons.mp hqb with hb | hqb2
          · exact (hsub _ (hdiag' q hq).1).2.2 hb.symm
          · rcases List.mem_cons.mp hqb2 with hb | hnil
            · exact (hsub _ (hdiag' q hq).2.1).2.2 hb.symm
            · exact (List.not_mem_nil hnil).elim

private lemma card_boxes_eq {n : ℕ} (σ : Rows n) (hσ : isPartition σ) :
    Fintype.card (Boxes σ) = n := by
  classical
  have hle : ∀ i : Fin n, σ i ≤ n := fun i => by
    have h1 := Finset.single_le_sum (fun j _ => Nat.zero_le (σ j)) (mem_univ i)
    have h2 := hσ.2
    omega
  let e : Boxes σ ≃ Σ i : Fin n, Fin (σ i) :=
    { toFun := fun b => ⟨b.1.1, ⟨b.1.2.val, b.2⟩⟩
      invFun := fun p => ⟨(p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hle p.1)⟩), p.2.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [hσ.2]

private lemma polytabloid_comp {n : ℕ} {σ : Rows n} (T : Boxes σ ≃ Fin n)
    (π : Equiv.Perm (Fin n)) (tab : Tabloid n) :
    polytabloid T (tab ∘ π) = polytabloid (T.trans π) tab := by
  classical
  unfold polytabloid
  dsimp only
  let conj : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => π * g * π⁻¹
      invFun := fun g => π⁻¹ * g * π
      left_inv := fun g => by group
      right_inv := fun g => by group }
  refine Finset.sum_nbij conj ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    intro i
    change ((T.trans π).symm ((π * g * π⁻¹) i)).val.2 = ((T.trans π).symm i).val.2
    have h1 : (T.trans π).symm ((π * g * π⁻¹) i) = T.symm (g (π.symm i)) := by
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have h2 : (T.trans π).symm i = T.symm (π.symm i) := by
      simp
    rw [h1, h2]
    exact hg (π.symm i)
  · intro g₁ _ g₂ _ h
    exact conj.injective h
  · intro g' hg'
    refine ⟨conj.symm g', ?_, conj.apply_symm_apply g'⟩
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hg' ⊢
    intro i
    have h := hg' (π i)
    have h1 : (T.trans π).symm (g' (π i)) = T.symm ((conj.symm g') i) := by
      simp [conj, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have h2 : (T.trans π).symm (π i) = T.symm i := by
      simp
    rw [h1, h2] at h
    exact h
  · intro g _
    have hsign : Equiv.Perm.sign (conj g) = Equiv.Perm.sign g := by
      change Equiv.Perm.sign (π * g * π⁻¹) = Equiv.Perm.sign g
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    have harg : ∀ i, (T.trans π).symm ((conj g).symm i) = T.symm (g.symm (π.symm i)) := by
      intro i
      change (T.trans π).symm ((π * g * π⁻¹)⁻¹ i) = T.symm (g⁻¹ (π⁻¹ i))
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hiff : (tab ∘ π = fun i => (T.symm (g.symm i)).val.1) ↔
        (tab = fun i => ((T.trans π).symm ((conj g).symm i)).val.1) := by
      constructor
      · intro h
        funext i
        rw [harg i]
        have h' := congrFun h (π.symm i)
        simpa [Function.comp_apply] using h'
      · intro h
        funext i
        have h' := congrFun h (π i)
        simp only [Function.comp_apply]
        rw [h', harg (π i), Equiv.symm_apply_apply]
    rw [hsign]
    by_cases hc : tab ∘ π = fun i => (T.symm (g.symm i)).val.1
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

private lemma exists_ordered_tableau {n : ℕ} (σ : Rows n) (hσ : isPartition σ)
    (M : Finset (Fin n × Fin n))
    (hpref : (∑ i ∈ univ.filter (fun i : Fin n => i.val < n - M.card), σ i) = n)
    (hlt : ∀ e ∈ M, e.1 < e.2)
    (hpw : (M : Set (Fin n × Fin n)).Pairwise
      (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)) :
    ∃ T : Boxes σ ≃ Fin n, ∀ e ∈ M,
      (T.symm e.1).val.2.val < (T.symm e.2).val.2.val ∧
      (T.symm e.2).val.1.val ≤ (T.symm e.1).val.1.val := by
  classical
  have h2m : 2 * M.card ≤ n := by
    let s1 := M.image Prod.fst
    let s2 := M.image Prod.snd
    have hdisj : Disjoint s1 s2 := by
      rw [disjoint_left]
      intro v hv1 hv2
      rcases mem_image.mp hv1 with ⟨e, he, rfl⟩
      rcases mem_image.mp hv2 with ⟨f, hf, hfe⟩
      by_cases hef : e = f
      · subst hef; exact (hlt e he).ne hfe.symm
      · exact (hpw he hf hef).2.1 hfe.symm
    have hc1 : s1.card = M.card :=
      card_image_of_injOn fun e he f hf h => by
        by_contra hne; exact (hpw he hf hne).1 h
    have hc2 : s2.card = M.card :=
      card_image_of_injOn fun e he f hf h => by
        by_contra hne; exact (hpw he hf hne).2.2.2 h
    have hu : (s1 ∪ s2).card ≤ n := by
      simpa using Finset.card_le_univ (s1 ∪ s2)
    rw [card_union_of_disjoint hdisj, hc1, hc2] at hu
    omega
  let σN : ℕ → ℕ := fun i => if h : i < n then σ ⟨i, h⟩ else 0
  have hsum_eq : ∑ i ∈ range n, σN i = n := by
    have h1 : ∑ i : Fin n, σ i = ∑ i : Fin n, σN i.val :=
      sum_congr rfl fun i _ => by simp [σN, i.isLt]
    rw [← Fin.sum_univ_eq_sum_range, ← h1, hσ.2]
  have hantiN : ∀ i j, i ≤ j → j < n → σN j ≤ σN i := by
    intro i j hij hj
    have hi : i < n := lt_of_le_of_lt hij hj
    simp only [σN, dif_pos hi, dif_pos hj]
    exact hσ.1 (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  have hcolN : M.card + ((range n).filter (fun i => 0 < σN i)).card ≤ ∑ i ∈ range n, σN i := by
    rw [hsum_eq]
    have hsub : (range n).filter (fun i => 0 < σN i) ⊆ range (n - M.card) := by
      intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      obtain ⟨hin, hpos⟩ := hi
      simp only [σN, dif_pos hin] at hpos
      by_contra hge
      have hnot : (⟨i, hin⟩ : Fin n) ∉ univ.filter (fun j : Fin n => j.val < n - M.card) := by
        simp; omega
      have hle := Finset.add_sum_erase (univ : Finset (Fin n)) σ (mem_univ ⟨i, hin⟩)
      have hsub2 : univ.filter (fun j : Fin n => j.val < n - M.card) ⊆
          (univ : Finset (Fin n)).erase ⟨i, hin⟩ := by
        intro j hj
        refine mem_erase.mpr ⟨fun heq => hnot (heq ▸ hj), mem_univ j⟩
      have hsum_sub := sum_le_sum_of_subset (f := σ) hsub2
      rw [hpref] at hsum_sub
      have htot := hσ.2
      omega
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    omega
  obtain ⟨L, hLlen, hLdiag, hLnodup⟩ := exists_young_matching n M.card σN hantiN (by omega) hcolN
  have hσ_le : ∀ i : Fin n, σ i ≤ n := fun i => by
    have h1 := Finset.single_le_sum (fun j _ => Nat.zero_le (σ j)) (mem_univ i)
    have h2 := hσ.2
    omega
  let toBox : ∀ p : ℕ × ℕ, InDiag σN n p → Boxes σ := fun p hp =>
    ⟨(⟨p.1, hp.1⟩, ⟨p.2, lt_of_lt_of_le (by simpa [σN, hp.1] using hp.2) (hσ_le ⟨p.1, hp.1⟩)⟩),
     by simpa [σN, hp.1] using hp.2⟩
  let eList : List (Fin n × Fin n) := M.toList
  have heLen : eList.length = M.card := Finset.length_toList M
  have hcard_L : L.length = eList.length := by rw [hLlen, heLen]
  let idxBox : Fin (2 * M.card) → Boxes σ := fun k =>
    if hk : k.val % 2 = 0 then
      let p := L[k.val / 2]'(by omega)
      toBox p.1 (hLdiag p (List.getElem_mem _)).1
    else
      let p := L[k.val / 2]'(by omega)
      toBox p.2 (hLdiag p (List.getElem_mem _)).2.1
  let idxVert : Fin (2 * M.card) → Fin n := fun k =>
    if k.val % 2 = 0 then
      (eList[k.val / 2]'(by omega)).1
    else
      (eList[k.val / 2]'(by omega)).2
  have hflat_get : ∀ k : Fin (2 * M.card),
      (L.flatMap fun p => [p.1, p.2])[k.val]'(by
        simp [List.length_flatMap, hLlen]; omega) =
      ((idxBox k).val.1.val, (idxBox k).val.2.val) := by
    intro k
    have hflat_eq : ∀ (Ls : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) (hi : i < 2 * Ls.length),
        (Ls.flatMap fun p => [p.1, p.2])[i]'(by simp [List.length_flatMap]; omega) =
        if i % 2 = 0 then (Ls[i / 2]'(by omega)).1 else (Ls[i / 2]'(by omega)).2 := by
      intro Ls
      induction Ls with
      | nil => intro i hi; simp at hi
      | cons hd tl ihL =>
        intro i hi
        match i with
        | 0 => simp
        | 1 => simp
        | i + 2 =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
          have h1 := ihL i (by simp at hi; omega)
          rw [h1]
          have hmod : (i + 2) % 2 = i % 2 := by omega
          have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
          simp [hmod, hdiv]
    rw [hflat_eq L k.val (by omega)]
    dsimp only [idxBox]
    split_ifs <;> rfl
  have hidxBox_inj : Function.Injective idxBox := by
    intro k₁ k₂ h
    have h1 := hflat_get k₁
    have h2 := hflat_get k₂
    rw [h] at h1
    have heq := h1.trans h2.symm
    have hfin : (⟨k₁.val, by simp [List.length_flatMap, hLlen]; omega⟩ :
        Fin (L.flatMap fun p => [p.1, p.2]).length) =
        ⟨k₂.val, by simp [List.length_flatMap, hLlen]; omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hLnodup) heq
    have hval : k₁.val = k₂.val :=
      congrArg (fun x : Fin (L.flatMap fun p => [p.1, p.2]).length => x.val) hfin
    exact Fin.ext hval
  have hidxVert_inj : Function.Injective idxVert := by
    intro k₁ k₂ h
    have heNodup : eList.Nodup := Finset.nodup_toList M
    have hmem1 : eList[k₁.val / 2]'(by omega) ∈ M :=
      (Finset.mem_toList).mp (List.getElem_mem _)
    have hmem2 : eList[k₂.val / 2]'(by omega) ∈ M :=
      (Finset.mem_toList).mp (List.getElem_mem _)
    dsimp only [idxVert] at h
    by_cases hp1 : k₁.val % 2 = 0 <;> by_cases hp2 : k₂.val % 2 = 0
    · rw [if_pos hp1, if_pos hp2] at h
      have heq : eList[k₁.val / 2]'(by omega) = eList[k₂.val / 2]'(by omega) := by
        by_contra hne; exact (hpw hmem1 hmem2 hne).1 h
      have hfin : (⟨k₁.val / 2, by omega⟩ : Fin eList.length) = ⟨k₂.val / 2, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp heNodup) heq
      have hdiv : k₁.val / 2 = k₂.val / 2 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
    · rw [if_pos hp1, if_neg hp2] at h
      by_cases heq : eList[k₁.val / 2]'(by omega) = eList[k₂.val / 2]'(by omega)
      · rw [heq] at h; exact ((hlt _ hmem2).ne h).elim
      · exact ((hpw hmem1 hmem2 heq).2.1 h).elim
    · rw [if_neg hp1, if_pos hp2] at h
      by_cases heq : eList[k₁.val / 2]'(by omega) = eList[k₂.val / 2]'(by omega)
      · rw [heq] at h; exact ((hlt _ hmem2).ne h.symm).elim
      · exact ((hpw hmem1 hmem2 heq).2.2.1 h).elim
    · rw [if_neg hp1, if_neg hp2] at h
      have heq : eList[k₁.val / 2]'(by omega) = eList[k₂.val / 2]'(by omega) := by
        by_contra hne; exact (hpw hmem1 hmem2 hne).2.2.2 h
      have hfin : (⟨k₁.val / 2, by omega⟩ : Fin eList.length) = ⟨k₂.val / 2, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp heNodup) heq
      have hdiv : k₁.val / 2 = k₂.val / 2 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  let Bset : Finset (Boxes σ) := univ.image idxBox
  let Vset : Finset (Fin n) := univ.image idxVert
  have hBcard : Bset.card = 2 * M.card := by
    rw [card_image_of_injective _ hidxBox_inj, card_univ, Fintype.card_fin]
  have hVcard : Vset.card = 2 * M.card := by
    rw [card_image_of_injective _ hidxVert_inj, card_univ, Fintype.card_fin]
  let eB : Fin (2 * M.card) ≃ {b : Boxes σ // b ∈ Bset} :=
    Equiv.ofBijective (fun k => ⟨idxBox k, mem_image_of_mem idxBox (mem_univ k)⟩)
      ⟨fun _ _ h => hidxBox_inj (congrArg Subtype.val h),
       fun ⟨_, hb⟩ => by
         rcases mem_image.mp hb with ⟨k, _, rfl⟩
         exact ⟨k, rfl⟩⟩
  let eV : Fin (2 * M.card) ≃ {v : Fin n // v ∈ Vset} :=
    Equiv.ofBijective (fun k => ⟨idxVert k, mem_image_of_mem idxVert (mem_univ k)⟩)
      ⟨fun _ _ h => hidxVert_inj (congrArg Subtype.val h),
       fun ⟨_, hv⟩ => by
         rcases mem_image.mp hv with ⟨k, _, rfl⟩
         exact ⟨k, rfl⟩⟩
  have hcompl_card : Fintype.card {b : Boxes σ // b ∉ Bset} = Fintype.card {v : Fin n // v ∉ Vset} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, card_boxes_eq σ hσ, Fintype.card_fin,
      hBcard, hVcard]
  let eRest : {b : Boxes σ // b ∉ Bset} ≃ {v : Fin n // v ∉ Vset} :=
    Fintype.equivOfCardEq hcompl_card
  let T : Boxes σ ≃ Fin n :=
    (Equiv.sumCompl (· ∈ Bset)).symm.trans
      ((Equiv.sumCongr (eB.symm.trans eV) eRest).trans (Equiv.sumCompl (· ∈ Vset)))
  have hT_idx : ∀ k : Fin (2 * M.card), T (idxBox k) = idxVert k := by
    intro k
    have hmem : idxBox k ∈ Bset := mem_image_of_mem idxBox (mem_univ k)
    change (Equiv.sumCompl (· ∈ Vset))
      ((Equiv.sumCongr (eB.symm.trans eV) eRest)
        ((Equiv.sumCompl (· ∈ Bset)).symm (idxBox k))) = idxVert k
    have h1 : (Equiv.sumCompl (· ∈ Bset)).symm (idxBox k) = Sum.inl (eB k) := by
      apply (Equiv.sumCompl (· ∈ Bset)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h1]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hT_pairs : ∀ e ∈ M,
      (T.symm e.1).val.2.val < (T.symm e.2).val.2.val ∧
      (T.symm e.2).val.1.val ≤ (T.symm e.1).val.1.val := by
    intro e he
    have heL : e ∈ eList := (Finset.mem_toList).mpr he
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem heL
    let k1 : Fin (2 * M.card) := ⟨2 * j, by omega⟩
    let k2 : Fin (2 * M.card) := ⟨2 * j + 1, by omega⟩
    have hv1 : idxVert k1 = e.1 := by
      dsimp only [idxVert, k1]
      rw [if_pos (by omega)]
      have : 2 * j / 2 = j := by omega
      simp [this, hje]
    have hv2 : idxVert k2 = e.2 := by
      dsimp only [idxVert, k2]
      rw [if_neg (by omega)]
      have : (2 * j + 1) / 2 = j := by omega
      simp [this, hje]
    have hTs1 : T.symm e.1 = idxBox k1 := by rw [← hv1, ← hT_idx k1, Equiv.symm_apply_apply]
    have hTs2 : T.symm e.2 = idxBox k2 := by rw [← hv2, ← hT_idx k2, Equiv.symm_apply_apply]
    rw [hTs1, hTs2]
    dsimp only [idxBox, k1, k2]
    rw [dif_pos (by omega), dif_neg (by omega)]
    have hdiv1 : 2 * j / 2 = j := by omega
    have hdiv2 : (2 * j + 1) / 2 = j := by omega
    have hd := hLdiag (L[j]'(by omega)) (List.getElem_mem _)
    dsimp only [toBox]
    simp only [hdiv1, hdiv2]
    exact ⟨hd.2.2.1, hd.2.2.2⟩
  exact ⟨T, hT_pairs⟩

private lemma exists_invariant_specht {n : ℕ} (σ : Rows n) (hσ : isPartition σ)
    (M : Finset (Fin n × Fin n))
    (hpref : (∑ i ∈ univ.filter (fun i : Fin n => i.val < n - M.card), σ i) = n)
    (hlt : ∀ e ∈ M, e.1 < e.2)
    (hpw : (M : Set (Fin n × Fin n)).Pairwise
      (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)) :
    ∃ x ∈ specht σ, x ≠ 0 ∧ ∀ e ∈ M, ∀ tab : Tabloid n, x (tab ∘ Equiv.swap e.1 e.2) = x tab := by
  classical
  obtain ⟨T, hT_pairs⟩ := exists_ordered_tableau σ hσ M hpref hlt hpw
  let mpFun : Finset (Fin n × Fin n) → Fin n → Fin n := fun S v =>
    if h1 : ∃ e ∈ S, v = e.1 then h1.choose.2
    else if h2 : ∃ e ∈ S, v = e.2 then h2.choose.1
    else v
  have hmp_e1 : ∀ {S}, S ⊆ M → ∀ e ∈ S, mpFun S e.1 = e.2 := by
    intro S hS e he
    have hex : ∃ f ∈ S, e.1 = f.1 := ⟨e, he, rfl⟩
    dsimp only [mpFun]
    rw [dif_pos hex]
    have hf : hex.choose ∈ S ∧ e.1 = hex.choose.1 := hex.choose_spec
    have hfe : hex.choose = e := by
      by_contra hne
      exact (hpw (hS hf.1) (hS he) hne).1 hf.2.symm
    rw [hfe]
  have hmp_e2 : ∀ {S}, S ⊆ M → ∀ e ∈ S, mpFun S e.2 = e.1 := by
    intro S hS e he
    have hnot1 : ¬ ∃ f ∈ S, e.2 = f.1 := by
      rintro ⟨f, hf, hfe⟩
      by_cases hfeq : e = f
      · subst hfeq; exact (hlt e (hS he)).ne hfe.symm
      · exact (hpw (hS he) (hS hf) hfeq).2.2.1 hfe
    have hex2 : ∃ f ∈ S, e.2 = f.2 := ⟨e, he, rfl⟩
    dsimp only [mpFun]
    rw [dif_neg hnot1, dif_pos hex2]
    have hf : hex2.choose ∈ S ∧ e.2 = hex2.choose.2 := hex2.choose_spec
    have hfe : hex2.choose = e := by
      by_contra hne
      exact (hpw (hS hf.1) (hS he) hne).2.2.2 hf.2.symm
    rw [hfe]
  have hmp_none : ∀ {S}, ∀ v, (∀ e ∈ S, v ≠ e.1 ∧ v ≠ e.2) → mpFun S v = v := by
    intro S v hv
    have h1 : ¬ ∃ e ∈ S, v = e.1 := by rintro ⟨e, he, rfl⟩; exact (hv e he).1 rfl
    have h2 : ¬ ∃ e ∈ S, v = e.2 := by rintro ⟨e, he, rfl⟩; exact (hv e he).2 rfl
    dsimp only [mpFun]
    rw [dif_neg h1, dif_neg h2]
  have hmp_inv : ∀ {S}, S ⊆ M → Function.Involutive (mpFun S) := by
    intro S hS v
    by_cases h1 : ∃ e ∈ S, v = e.1
    · rcases h1 with ⟨e, he, rfl⟩
      rw [hmp_e1 hS e he, hmp_e2 hS e he]
    · by_cases h2 : ∃ e ∈ S, v = e.2
      · rcases h2 with ⟨e, he, rfl⟩
        rw [hmp_e2 hS e he, hmp_e1 hS e he]
      · have hv : ∀ e ∈ S, v ≠ e.1 ∧ v ≠ e.2 := fun e he =>
          ⟨fun h => h1 ⟨e, he, h⟩, fun h => h2 ⟨e, he, h⟩⟩
        rw [hmp_none v hv, hmp_none v hv]
  let matchPerm : ∀ S : Finset (Fin n × Fin n), S ⊆ M → Equiv.Perm (Fin n) := fun S hS =>
    (hmp_inv hS).toPerm (mpFun S)
  let x : Tabloid n → ℝ := fun tab =>
    ∑ S ∈ M.powerset.attach, polytabloid (T.trans (matchPerm S.1 (mem_powerset.mp S.2))) tab
  have hx_mem : x ∈ specht σ := by
    have hfun : x = ∑ S ∈ M.powerset.attach,
        polytabloid (T.trans (matchPerm S.1 (mem_powerset.mp S.2))) := by
      funext tab
      simp [x]
    rw [hfun]
    exact Submodule.sum_mem _ fun S _ => Submodule.subset_span ⟨_, rfl⟩
  have hx_inv : ∀ e ∈ M, ∀ tab : Tabloid n, x (tab ∘ Equiv.swap e.1 e.2) = x tab := by
    intro e he tab
    dsimp only [x]
    let flip : {S // S ∈ M.powerset} → {S // S ∈ M.powerset} := fun S =>
      ⟨symmDiff S.1 {e}, mem_powerset.mpr fun f hf => by
        rcases Finset.mem_symmDiff.mp hf with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact mem_powerset.mp S.2 h1
        · rw [mem_singleton.mp h1]; exact he⟩
    have hflip_inv : Function.Involutive flip := fun ⟨S, hS⟩ => by
      apply Subtype.ext
      change symmDiff (symmDiff S {e}) {e} = S
      simp
    refine Finset.sum_nbij flip (fun _ _ => mem_attach _ _)
      (fun a _ b _ h => hflip_inv.injective h)
      (fun b _ => ⟨flip b, mem_attach _ _, hflip_inv b⟩) ?_
    intro ⟨S, hS⟩ _
    have hSm : S ⊆ M := mem_powerset.mp hS
    have hFm : (flip ⟨S, hS⟩).1 ⊆ M := mem_powerset.mp (flip ⟨S, hS⟩).2
    rw [← polytabloid_comp, ← polytabloid_comp]
    congr 1
    funext v
    change tab (Equiv.swap e.1 e.2 (mpFun S v)) = tab (mpFun (symmDiff S {e}) v)
    congr 1
    by_cases hv1 : v = e.1
    · subst hv1
      by_cases heS : e ∈ S
      · rw [hmp_e1 hSm e heS, Equiv.swap_apply_right]
        have hnot : ∀ f ∈ symmDiff S {e}, e.1 ≠ f.1 ∧ e.1 ≠ f.2 := by
          intro f hf
          have hfe : f ≠ e := by
            intro h; subst h
            rcases Finset.mem_symmDiff.mp hf with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2 (mem_singleton_self _)
            · exact h2 heS
          have hfM : f ∈ M := hFm hf
          exact ⟨(hpw he hfM hfe.symm).1, (hpw he hfM hfe.symm).2.1⟩
        exact (hmp_none e.1 hnot).symm
      · have hnot : ∀ f ∈ S, e.1 ≠ f.1 ∧ e.1 ≠ f.2 := by
          intro f hf
          have hfe : f ≠ e := fun h => heS (h ▸ hf)
          exact ⟨(hpw he (hSm hf) hfe.symm).1, (hpw he (hSm hf) hfe.symm).2.1⟩
        rw [hmp_none e.1 hnot, Equiv.swap_apply_left]
        have heF : e ∈ symmDiff S {e} := Finset.mem_symmDiff.mpr (Or.inr ⟨mem_singleton_self e, heS⟩)
        exact (hmp_e1 hFm e heF).symm
    · by_cases hv2 : v = e.2
      · subst hv2
        by_cases heS : e ∈ S
        · rw [hmp_e2 hSm e heS, Equiv.swap_apply_left]
          have hnot : ∀ f ∈ symmDiff S {e}, e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
            intro f hf
            have hfe : f ≠ e := by
              intro h; subst h
              rcases Finset.mem_symmDiff.mp hf with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2 (mem_singleton_self _)
              · exact h2 heS
            exact ⟨(hpw he (hFm hf) hfe.symm).2.2.1, (hpw he (hFm hf) hfe.symm).2.2.2⟩
          exact (hmp_none e.2 hnot).symm
        · have hnot : ∀ f ∈ S, e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
            intro f hf
            have hfe : f ≠ e := fun h => heS (h ▸ hf)
            exact ⟨(hpw he (hSm hf) hfe.symm).2.2.1, (hpw he (hSm hf) hfe.symm).2.2.2⟩
          rw [hmp_none e.2 hnot, Equiv.swap_apply_right]
          have heF : e ∈ symmDiff S {e} := Finset.mem_symmDiff.mpr (Or.inr ⟨mem_singleton_self e, heS⟩)
          exact (hmp_e2 hFm e heF).symm
      · by_cases h1 : ∃ f ∈ S, v = f.1
        · rcases h1 with ⟨f, hfS, rfl⟩
          have hfe : f ≠ e := fun h => hv1 (congrArg Prod.fst h)
          have hfF : f ∈ symmDiff S {e} :=
            Finset.mem_symmDiff.mpr (Or.inl ⟨hfS, by simp [hfe]⟩)
          rw [hmp_e1 hSm f hfS, hmp_e1 hFm f hfF]
          exact Equiv.swap_apply_of_ne_of_ne (hpw (hSm hfS) he hfe).2.2.1 (hpw (hSm hfS) he hfe).2.2.2
        · by_cases h2 : ∃ f ∈ S, v = f.2
          · rcases h2 with ⟨f, hfS, rfl⟩
            have hfe : f ≠ e := fun h => hv2 (congrArg Prod.snd h)
            have hfF : f ∈ symmDiff S {e} :=
              Finset.mem_symmDiff.mpr (Or.inl ⟨hfS, by simp [hfe]⟩)
            rw [hmp_e2 hSm f hfS, hmp_e2 hFm f hfF]
            exact Equiv.swap_apply_of_ne_of_ne (hpw (hSm hfS) he hfe).1 (hpw (hSm hfS) he hfe).2.1
          · have hnotS : ∀ f ∈ S, v ≠ f.1 ∧ v ≠ f.2 := fun f hf =>
              ⟨fun h => h1 ⟨f, hf, h⟩, fun h => h2 ⟨f, hf, h⟩⟩
            have hnotF : ∀ f ∈ symmDiff S {e}, v ≠ f.1 ∧ v ≠ f.2 := by
              intro f hf
              rcases Finset.mem_symmDiff.mp hf with ⟨hfS, _⟩ | ⟨hf1, _⟩
              · exact hnotS f hfS
              · rw [mem_singleton.mp hf1]; exact ⟨hv1, hv2⟩
            rw [hmp_none v hnotS, hmp_none v hnotF]
            exact Equiv.swap_apply_of_ne_of_ne hv1 hv2
  let tab0 : Tabloid n := fun i => (T.symm i).val.1
  have hterm_nonneg : ∀ S : {S // S ∈ M.powerset},
      0 ≤ polytabloid (T.trans (matchPerm S.1 (mem_powerset.mp S.2))) tab0 := by
    intro ⟨S, hS⟩
    have hSm : S ⊆ M := mem_powerset.mp hS
    rw [← polytabloid_comp]
    unfold polytabloid
    dsimp only
    refine sum_nonneg fun g hg => ?_
    simp only [mem_filter, mem_univ, true_and] at hg
    by_cases heq : tab0 ∘ matchPerm S hSm = fun i => (T.symm (g.symm i)).val.1
    · rw [if_pos heq]
      have hg_one : g = 1 := by
        let row : Fin n → ℤ := fun v => ((T.symm v).val.1.val : ℤ)
        let col : Fin n → ℤ := fun v => ((T.symm v).val.2.val : ℤ)
        have hcol_g : ∀ v, col (g.symm v) = col v := by
          intro v
          have h := hg (g.symm v)
          rw [Equiv.apply_symm_apply] at h
          exact congrArg (fun x : Fin n => (x.val : ℤ)) h.symm
        have hrow_eq : ∀ v, row (matchPerm S hSm v) = row (g.symm v) := fun v =>
          congrArg (fun x : Fin n => (x.val : ℤ)) (congrFun heq v)
        have hphi_rhs : ∑ v : Fin n, col v * row (g.symm v) = ∑ v : Fin n, col v * row v := by
          calc ∑ v : Fin n, col v * row (g.symm v)
              = ∑ v : Fin n, col (g.symm v) * row (g.symm v) :=
                sum_congr rfl fun v _ => by rw [hcol_g v]
            _ = ∑ v : Fin n, col v * row v := Equiv.sum_comp g.symm (fun v => col v * row v)
        have hphi_diff : ∑ v : Fin n, col v * (row (matchPerm S hSm v) - row v) = 0 := by
          rw [sum_congr rfl fun v _ => by rw [mul_sub, hrow_eq v], sum_sub_distrib, hphi_rhs, sub_self]
        let fpair : Fin n × Fin n → ℤ := fun e =>
          (col e.2 - col e.1) * (row e.1 - row e.2)
        have hdiff_eq : ∑ v : Fin n, col v * (row (matchPerm S hSm v) - row v) =
            ∑ e ∈ S, fpair e := by
          let U1 := S.image Prod.fst
          let U2 := S.image Prod.snd
          have hdisj : Disjoint U1 U2 := by
            rw [disjoint_left]
            intro v h1 h2
            rcases mem_image.mp h1 with ⟨e, he, rfl⟩
            rcases mem_image.mp h2 with ⟨f, hf, hfe⟩
            by_cases hef : e = f
            · subst hef; exact (hlt e (hSm he)).ne hfe.symm
            · exact (hpw (hSm he) (hSm hf) hef).2.1 hfe.symm
          have hzero_out : ∀ v ∈ univ, v ∉ U1 ∪ U2 →
              col v * (row (matchPerm S hSm v) - row v) = 0 := by
            intro v _ hv
            have hnot : ∀ e ∈ S, v ≠ e.1 ∧ v ≠ e.2 := by
              intro e he
              exact ⟨fun h => hv (mem_union_left _ (mem_image.mpr ⟨e, he, h.symm⟩)),
                     fun h => hv (mem_union_right _ (mem_image.mpr ⟨e, he, h.symm⟩))⟩
            change col v * (row (mpFun S v) - row v) = 0
            rw [hmp_none v hnot, sub_self, mul_zero]
          rw [← sum_subset (subset_univ (U1 ∪ U2)) hzero_out, sum_union hdisj]
          have hsum1 : ∑ v ∈ U1, col v * (row (matchPerm S hSm v) - row v) =
              ∑ e ∈ S, col e.1 * (row e.2 - row e.1) := by
            rw [sum_image (fun e he f hf h => by
              by_contra hne; exact (hpw (hSm he) (hSm hf) hne).1 h)]
            refine sum_congr rfl fun e he => ?_
            change col e.1 * (row (mpFun S e.1) - row e.1) = _
            rw [hmp_e1 hSm e he]
          have hsum2 : ∑ v ∈ U2, col v * (row (matchPerm S hSm v) - row v) =
              ∑ e ∈ S, col e.2 * (row e.1 - row e.2) := by
            rw [sum_image (fun e he f hf h => by
              by_contra hne; exact (hpw (hSm he) (hSm hf) hne).2.2.2 h)]
            refine sum_congr rfl fun e he => ?_
            change col e.2 * (row (mpFun S e.2) - row e.2) = _
            rw [hmp_e2 hSm e he]
          rw [hsum1, hsum2, ← sum_add_distrib]
          refine sum_congr rfl fun e _ => by dsimp only [fpair]; ring
        rw [hdiff_eq] at hphi_diff
        have hfpair_nn : ∀ e ∈ S, 0 ≤ fpair e := by
          intro e he
          obtain ⟨hc, hr⟩ := hT_pairs e (hSm he)
          dsimp only [fpair, col, row]
          have h1 : (0 : ℤ) < (T.symm e.2).val.2.val - (T.symm e.1).val.2.val := by omega
          have h2 : (0 : ℤ) ≤ (T.symm e.1).val.1.val - (T.symm e.2).val.1.val := by omega
          nlinarith
        have hrows_same : ∀ e ∈ S, row e.1 = row e.2 := by
          intro e he
          have h0 := (sum_eq_zero_iff_of_nonneg hfpair_nn).mp hphi_diff e he
          obtain ⟨hc, _⟩ := hT_pairs e (hSm he)
          dsimp only [fpair, col, row] at h0 ⊢
          have h1 : (0 : ℤ) < (T.symm e.2).val.2.val - (T.symm e.1).val.2.val := by omega
          nlinarith
        have hrow_fix : ∀ v, row (matchPerm S hSm v) = row v := by
          intro v
          by_cases h1 : ∃ e ∈ S, v = e.1
          · rcases h1 with ⟨e, he, rfl⟩
            change row (mpFun S e.1) = row e.1
            rw [hmp_e1 hSm e he, hrows_same e he]
          · by_cases h2 : ∃ e ∈ S, v = e.2
            · rcases h2 with ⟨e, he, rfl⟩
              change row (mpFun S e.2) = row e.2
              rw [hmp_e2 hSm e he, hrows_same e he]
            · change row (mpFun S v) = row v
              rw [hmp_none v fun e he => ⟨fun h => h1 ⟨e, he, h⟩, fun h => h2 ⟨e, he, h⟩⟩]
        exact Equiv.Perm.ext fun v => by
          apply T.symm.injective
          apply Subtype.ext
          apply Prod.ext
          · apply Fin.ext
            simp only [Equiv.Perm.coe_one, id_eq]
            have h1 := hrow_eq (g v)
            have h2 := hrow_fix (g v)
            rw [Equiv.symm_apply_apply] at h1
            dsimp only [row] at h1 h2
            omega
          · apply Fin.ext
            simp only [Equiv.Perm.coe_one, id_eq]
            have h := hg v
            exact congrArg Fin.val h
      rw [hg_one]
      simp
    · rw [if_neg heq]
  let S0 : {S // S ∈ M.powerset} := ⟨∅, mem_powerset.mpr (empty_subset M)⟩
  have hzero_term : polytabloid (T.trans (matchPerm S0.1 (mem_powerset.mp S0.2))) tab0 = 1 := by
    rw [← polytabloid_comp]
    have hmp0 : matchPerm S0.1 (mem_powerset.mp S0.2) = 1 :=
      Equiv.Perm.ext fun v => hmp_none (S := ∅) v (by simp)
    rw [hmp0]
    unfold polytabloid
    dsimp only
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · have h1 : tab0 ∘ (1 : Equiv.Perm (Fin n)) = fun i => (T.symm ((1 : Equiv.Perm (Fin n)).symm i)).val.1 := by
        funext i; rfl
      rw [if_pos h1]
      simp
    · intro g hg hg1
      simp only [mem_filter, mem_univ, true_and] at hg
      rw [if_neg]
      intro htab
      apply hg1
      exact Equiv.Perm.ext fun v => by
        apply T.symm.injective
        apply Subtype.ext
        apply Prod.ext
        · have h := congrFun htab (g v)
          simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.symm_apply_apply] at h
          exact h
        · exact hg v
    · intro h1
      exfalso
      exact h1 (mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩)
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 : x tab0 = 0 := congrFun hx0 tab0
    have hge : (1 : ℝ) ≤ x tab0 := by
      let F : {S // S ∈ M.powerset} → ℝ := fun S =>
        polytabloid (T.trans (matchPerm S.1 (mem_powerset.mp S.2))) tab0
      change (1 : ℝ) ≤ ∑ S ∈ M.powerset.attach, F S
      have hF0 : F S0 = 1 := hzero_term
      rw [← hF0]
      exact Finset.single_le_sum (fun S _ => hterm_nonneg S) (mem_attach _ S0)
    rw [h0] at hge
    norm_num at hge
  exact ⟨x, hx_mem, hx_ne, hx_inv⟩

private lemma pair_energy_nonneg {n : ℕ} (x : Tabloid n → ℝ) (i j : Fin n) :
    0 ≤ ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) := by
  let s := Equiv.swap i j
  let e : Tabloid n ≃ Tabloid n := Equiv.arrowCongr s (Equiv.refl (Fin n))
  have h1 : ∑ tab : Tabloid n, x (tab ∘ s) ^ 2 = ∑ tab : Tabloid n, (x tab) ^ 2 :=
    Equiv.sum_comp e (fun tab => (x tab) ^ 2)
  have h2 : ∑ tab : Tabloid n, x (tab ∘ s) * x tab = ∑ tab : Tabloid n, x tab * x (tab ∘ s) := by
    refine sum_congr rfl fun tab _ => mul_comm _ _
  have hsq : 0 ≤ ∑ tab : Tabloid n, (x tab - x (tab ∘ s)) ^ 2 :=
    sum_nonneg fun tab _ => sq_nonneg _
  have hexp : ∑ tab : Tabloid n, (x tab - x (tab ∘ s)) ^ 2 =
      2 * ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ s)) := by
    have hpt1 : ∀ tab : Tabloid n, (x tab - x (tab ∘ s)) ^ 2 =
        (x tab) ^ 2 - 2 * (x tab * x (tab ∘ s)) + x (tab ∘ s) ^ 2 := fun _ => by ring
    have ha : ∑ tab : Tabloid n, (x tab - x (tab ∘ s)) ^ 2 =
        (∑ tab : Tabloid n, (x tab) ^ 2) - 2 * (∑ tab : Tabloid n, x tab * x (tab ∘ s)) +
          ∑ tab : Tabloid n, x (tab ∘ s) ^ 2 := by
      simp_rw [hpt1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hpt2 : ∀ tab : Tabloid n, x tab * (x tab - x (tab ∘ s)) =
        (x tab) ^ 2 - x tab * x (tab ∘ s) := fun _ => by ring
    have hb : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ s)) =
        (∑ tab : Tabloid n, (x tab) ^ 2) - ∑ tab : Tabloid n, x tab * x (tab ∘ s) := by
      simp_rw [hpt2, sum_sub_distrib]
    linarith
  linarith

private lemma pair_energy_le_two {n : ℕ} (x : Tabloid n → ℝ) (i j : Fin n) :
    ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) ≤
      2 * ∑ tab : Tabloid n, (x tab) ^ 2 := by
  let s := Equiv.swap i j
  let e : Tabloid n ≃ Tabloid n := Equiv.arrowCongr s (Equiv.refl (Fin n))
  have h1 : ∑ tab : Tabloid n, x (tab ∘ s) ^ 2 = ∑ tab : Tabloid n, (x tab) ^ 2 :=
    Equiv.sum_comp e (fun tab => (x tab) ^ 2)
  have hsq : 0 ≤ ∑ tab : Tabloid n, (x tab + x (tab ∘ s)) ^ 2 :=
    sum_nonneg fun tab _ => sq_nonneg _
  have hpt1 : ∀ tab : Tabloid n, (x tab + x (tab ∘ s)) ^ 2 =
      (x tab) ^ 2 + 2 * (x tab * x (tab ∘ s)) + x (tab ∘ s) ^ 2 := fun _ => by ring
  have ha : ∑ tab : Tabloid n, (x tab + x (tab ∘ s)) ^ 2 =
      (∑ tab : Tabloid n, (x tab) ^ 2) + 2 * (∑ tab : Tabloid n, x tab * x (tab ∘ s)) +
        ∑ tab : Tabloid n, x (tab ∘ s) ^ 2 := by
    simp_rw [hpt1, sum_add_distrib, ← mul_sum]
  have hpt2 : ∀ tab : Tabloid n, x tab * (x tab - x (tab ∘ s)) =
      (x tab) ^ 2 - x tab * x (tab ∘ s) := fun _ => by ring
  have hb : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ s)) =
      (∑ tab : Tabloid n, (x tab) ^ 2) - ∑ tab : Tabloid n, x tab * x (tab ∘ s) := by
    simp_rw [hpt2, sum_sub_distrib]
  linarith

private lemma pair_energy_le_three_halves {n : ℕ} (x : Tabloid n → ℝ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinv : ∀ tab : Tabloid n, x (tab ∘ Equiv.swap a c) = x tab) :
    ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap a b)) ≤
      (3 / 2 : ℝ) * ∑ tab : Tabloid n, (x tab) ^ 2 := by
  let s := Equiv.swap a c
  let t1 := Equiv.swap a b
  let t2 := Equiv.swap c b
  let e1 : Tabloid n ≃ Tabloid n := Equiv.arrowCongr t1 (Equiv.refl (Fin n))
  let e2 : Tabloid n ≃ Tabloid n := Equiv.arrowCongr t2 (Equiv.refl (Fin n))
  let es : Tabloid n ≃ Tabloid n := Equiv.arrowCongr s (Equiv.refl (Fin n))
  have hst1s : ∀ v, s (t1 (s v)) = t2 v := by
    intro v
    dsimp only [s, t1, t2]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have ht2t1 : ∀ v, t1 (t2 v) = s (t1 v) := by
    intro v
    dsimp only [s, t1, t2]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hn1 : ∑ tab : Tabloid n, x (tab ∘ t1) ^ 2 = ∑ tab : Tabloid n, (x tab) ^ 2 :=
    Equiv.sum_comp e1 (fun tab => (x tab) ^ 2)
  have hn2 : ∑ tab : Tabloid n, x (tab ∘ t2) ^ 2 = ∑ tab : Tabloid n, (x tab) ^ 2 :=
    Equiv.sum_comp e2 (fun tab => (x tab) ^ 2)
  have hcross1 : ∑ tab : Tabloid n, x tab * x (tab ∘ t2) =
      ∑ tab : Tabloid n, x tab * x (tab ∘ t1) := by
    calc ∑ tab : Tabloid n, x tab * x (tab ∘ t2)
        = ∑ tab : Tabloid n, x (tab ∘ s) * x ((tab ∘ s) ∘ t2) :=
          (Equiv.sum_comp es (fun tab => x tab * x (tab ∘ t2))).symm
      _ = ∑ tab : Tabloid n, x tab * x ((tab ∘ t1) ∘ s) := by
          refine sum_congr rfl fun tab _ => ?_
          rw [hinv tab]
          congr 2
          funext v
          simp only [Function.comp_apply]
          have h := congrArg s (hst1s v)
          have hs2 : ∀ u, s (s u) = u := fun u => Equiv.swap_apply_self a c u
          rw [hs2] at h
          rw [← h]
      _ = ∑ tab : Tabloid n, x tab * x (tab ∘ t1) :=
          sum_congr rfl fun tab _ => by rw [hinv (tab ∘ t1)]
  have hcross2 : ∑ tab : Tabloid n, x (tab ∘ t1) * x (tab ∘ t2) =
      ∑ tab : Tabloid n, x tab * x (tab ∘ t1) := by
    calc ∑ tab : Tabloid n, x (tab ∘ t1) * x (tab ∘ t2)
        = ∑ tab : Tabloid n, x ((tab ∘ t1) ∘ t1) * x ((tab ∘ t1) ∘ t2) :=
          (Equiv.sum_comp e1 (fun tab => x (tab ∘ t1) * x (tab ∘ t2))).symm
      _ = ∑ tab : Tabloid n, x tab * x ((tab ∘ s) ∘ t1) := by
          refine sum_congr rfl fun tab _ => ?_
          have h1 : (tab ∘ t1) ∘ t1 = tab := by funext v; simp [t1]
          have h2 : (tab ∘ t1) ∘ t2 = (tab ∘ s) ∘ t1 := by
            funext v; simp only [Function.comp_apply]; rw [ht2t1 v]
          rw [h1, h2]
      _ = ∑ tab : Tabloid n, x tab * x (tab ∘ t2) := by
          refine sum_congr rfl fun tab _ => ?_
          rw [← hinv ((tab ∘ s) ∘ t1)]
          congr 2
          funext v
          simp only [Function.comp_apply]
          rw [hst1s v]
      _ = ∑ tab : Tabloid n, x tab * x (tab ∘ t1) := hcross1
  have hsq : 0 ≤ ∑ tab : Tabloid n, (x tab + x (tab ∘ t1) + x (tab ∘ t2)) ^ 2 :=
    sum_nonneg fun tab _ => sq_nonneg _
  have hexp : ∑ tab : Tabloid n, (x tab + x (tab ∘ t1) + x (tab ∘ t2)) ^ 2 =
      (∑ tab : Tabloid n, (x tab) ^ 2) + (∑ tab : Tabloid n, x (tab ∘ t1) ^ 2) +
      (∑ tab : Tabloid n, x (tab ∘ t2) ^ 2) +
      2 * (∑ tab : Tabloid n, x tab * x (tab ∘ t1)) +
      2 * (∑ tab : Tabloid n, x tab * x (tab ∘ t2)) +
      2 * (∑ tab : Tabloid n, x (tab ∘ t1) * x (tab ∘ t2)) := by
    have hpt : ∀ tab : Tabloid n, (x tab + x (tab ∘ t1) + x (tab ∘ t2)) ^ 2 =
        (x tab) ^ 2 + x (tab ∘ t1) ^ 2 + x (tab ∘ t2) ^ 2 +
        2 * (x tab * x (tab ∘ t1)) + 2 * (x tab * x (tab ∘ t2)) +
        2 * (x (tab ∘ t1) * x (tab ∘ t2)) := fun _ => by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
  have hb : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ t1)) =
      (∑ tab : Tabloid n, (x tab) ^ 2) - ∑ tab : Tabloid n, x tab * x (tab ∘ t1) := by
    simp_rw [mul_sub, ← sq, sum_sub_distrib]
  linarith

private lemma proof_body :
    ∀ (n : ℕ) (σ : Rows n), isPartition σ →
      ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
      let W := fun A : Finset (Fin n) =>
        ∑ i ∈ A, ∑ j ∈ A, if i < j then w i j else 0
      ∀ (M : Finset (Fin n × Fin n)) (U : Finset (Fin n)),
        (∑ i ∈ univ.filter (fun i : Fin n => i.val < n - M.card), σ i) = n →
        (∀ e ∈ M, e.1 < e.2) →
        (M : Set (Fin n × Fin n)).Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) →
        (∀ v, v ∈ U ↔ ∀ e ∈ M, v ≠ e.1 ∧ v ≠ e.2) →
        minEigenvalue σ w ≤
          3 / 2 * (W univ - (∑ e ∈ M, w e.1 e.2)) + W U / 2 := by
  classical
  intro n σ hσ w hw W M U hpref hlt hpw hU
  obtain ⟨x, hx_mem, hx_ne, hx_inv⟩ := exists_invariant_specht σ hσ M hpref hlt hpw
  set N2 : ℝ := ∑ tab : Tabloid n, (x tab) ^ 2 with hN2_def
  have hN2_pos : 0 < N2 := by
    have hne : ∃ tab : Tabloid n, x tab ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_ne (funext h)
    obtain ⟨tab, htab⟩ := hne
    have hpos : 0 < (x tab) ^ 2 := sq_pos_of_ne_zero htab
    exact lt_of_lt_of_le hpos (single_le_sum (fun t _ => sq_nonneg (x t)) (mem_univ tab))
  have hbdd : BddBelow {r | ∃ y ∈ specht σ, y ≠ 0 ∧
      r = energy w y / (∑ tab : Tabloid n, (y tab) ^ 2)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, _, rfl⟩
    refine div_nonneg ?_ (sum_nonneg fun tab _ => sq_nonneg (y tab))
    unfold energy
    refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
    exact mul_nonneg (hw i j (mem_filter.mp hj).2) (pair_energy_nonneg y i j)
  have hle_ray : minEigenvalue σ w ≤ energy w x / N2 :=
    csInf_le hbdd ⟨x, hx_mem, hx_ne, rfl⟩
  refine hle_ray.trans ?_
  rw [div_le_iff₀ hN2_pos]
  let indM : Fin n → Fin n → ℝ := fun i j => if (i, j) ∈ M then 1 else 0
  let indU : Fin n → Fin n → ℝ := fun i j => if i ∈ U ∧ j ∈ U then 1 else 0
  have hpt : ∀ i j : Fin n, i < j →
      w i j * (∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j))) ≤
        (3 / 2 * (1 - indM i j) + (1 / 2) * indU i j) * w i j * N2 := by
    intro i j hij
    have hw_nn : 0 ≤ w i j := hw i j hij
    by_cases hm : (i, j) ∈ M
    · have hu : ¬ (i ∈ U ∧ j ∈ U) := fun ⟨hiU, _⟩ => ((hU i).mp hiU (i, j) hm).1 rfl
      have hq0 : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) = 0 := by
        refine sum_eq_zero fun tab _ => ?_
        rw [hx_inv (i, j) hm tab, sub_self, mul_zero]
      simp [indM, indU, hm, hu, hq0]
    · by_cases hu : i ∈ U ∧ j ∈ U
      · simp only [indM, indU, if_neg hm, if_pos hu]
        have h2 := pair_energy_le_two x i j
        have hmul := mul_le_mul_of_nonneg_left h2 hw_nn
        linarith
      · simp only [indM, indU, if_neg hm, if_neg hu]
        have hnot : (∃ e ∈ M, i = e.1 ∨ i = e.2) ∨ (∃ e ∈ M, j = e.1 ∨ j = e.2) := by
          by_contra hall
          push Not at hall
          exact hu ⟨(hU i).mpr fun e he => hall.1 e he, (hU j).mpr fun e he => hall.2 e he⟩
        have h32 : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) ≤ (3 / 2 : ℝ) * N2 := by
          rcases hnot with ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl | rfl⟩
          · have hjne : j ≠ e.2 := fun h => hm (h ▸ he)
            exact pair_energy_le_three_halves x hij.ne (hlt e he).ne hjne (hx_inv e he)
          · have hjne : j ≠ e.1 := fun h => by
              have := hlt e he; omega
            have hinv' : ∀ tab, x (tab ∘ Equiv.swap e.2 e.1) = x tab := fun tab => by
              rw [Equiv.swap_comm]; exact hx_inv e he tab
            exact pair_energy_le_three_halves x hij.ne (hlt e he).ne.symm hjne hinv'
          · have hine : i ≠ e.2 := fun h => by
              have := hlt e he; omega
            have hcomm : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i e.1)) =
                ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap e.1 i)) := by
              simp_rw [Equiv.swap_comm i e.1]
            rw [hcomm]
            exact pair_energy_le_three_halves x hij.ne.symm (hlt e he).ne hine (hx_inv e he)
          · have hine : i ≠ e.1 := fun h => hm (h ▸ he)
            have hcomm : ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i e.2)) =
                ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap e.2 i)) := by
              simp_rw [Equiv.swap_comm i e.2]
            rw [hcomm]
            have hinv' : ∀ tab, x (tab ∘ Equiv.swap e.2 e.1) = x tab := fun tab => by
              rw [Equiv.swap_comm]; exact hx_inv e he tab
            exact pair_energy_le_three_halves x hij.ne.symm (hlt e he).ne.symm hine hinv'
        have hmul := mul_le_mul_of_nonneg_left h32 hw_nn
        linarith
  have hsum_bound : energy w x ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (3 / 2 * (1 - indM i j) + (1 / 2) * indU i j) * w i j * N2 else 0 := by
    unfold energy
    refine sum_le_sum fun i _ => ?_
    rw [sum_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs with hij
    · exact hpt i j hij
    · exact le_rfl
  have hsum_M : ∑ i : Fin n, ∑ j : Fin n, (if i < j then indM i j * w i j else 0) =
      ∑ e ∈ M, w e.1 e.2 := by
    rw [← Finset.sum_product']
    have hsub : M ⊆ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) := subset_univ M
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun e he => ?_
      simp [indM, hlt e he, he]
    · intro e _ heM
      simp [indM, heM]
  have hsum_U : ∑ i : Fin n, ∑ j : Fin n, (if i < j then indU i j * w i j else 0) = W U := by
    dsimp only [W]
    rw [← sum_subset (subset_univ U) (fun i _ hiU => by
      refine sum_eq_zero fun j _ => ?_; simp [indU, hiU])]
    refine sum_congr rfl fun i hiU => ?_
    rw [← sum_subset (subset_univ U) (fun j _ hjU => by simp [indU, hjU])]
    refine sum_congr rfl fun j hjU => ?_
    simp [indU, hiU, hjU]
  have hrhs_eq : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then (3 / 2 * (1 - indM i j) + (1 / 2) * indU i j) * w i j * N2 else 0) =
      (3 / 2 * (W univ - ∑ e ∈ M, w e.1 e.2) + W U / 2) * N2 := by
    have hsplit : ∀ i j : Fin n,
        (if i < j then (3 / 2 * (1 - indM i j) + (1 / 2) * indU i j) * w i j * N2 else 0) =
        ((3 / 2 : ℝ) * (if i < j then w i j else 0) -
         (3 / 2 : ℝ) * (if i < j then indM i j * w i j else 0) +
         (1 / 2 : ℝ) * (if i < j then indU i j * w i j else 0)) * N2 := by
      intro i j
      split_ifs <;> ring
    simp_rw [hsplit, ← sum_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hsum_M, hsum_U]
    dsimp only [W]
    ring
  linarith

end OMA.P_arxiv_2610_22151_R3_H2

theorem OMA.solution : OMA.R_arxiv_2610_22151_R3.H2 :=
  OMA.P_arxiv_2610_22151_R3_H2.proof_body
