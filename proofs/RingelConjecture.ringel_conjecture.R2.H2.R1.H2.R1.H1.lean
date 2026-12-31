import OMAReductions.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Proof_Ringel_R2_H2_R1_H2_R1_H1

open SimpleGraph Finset
open scoped Classical

/-- Rosa's cyclic shift theorem for rho-labelings: any injection `g : V ↪ Fin (2 * n + 1)`
whose edges realize every difference `1, ..., n` yields a cyclic Ringel decomposition of
`K_{2n+1}`. -/
private theorem rho_implies_ringel {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (g : V ↪ Fin (2 * n + 1))
    (hrho : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let E : Fin (2 * n + 1) ≃ ZMod (2 * n + 1) := ZMod.finEquiv (2 * n + 1)
  let gv : V → ZMod (2 * n + 1) := fun v => ((g v).val : ZMod (2 * n + 1))
  have hgv_inj : Function.Injective gv := by
    intro u v heq
    have hu : (gv u).val = (g u).val := ZMod.val_natCast_of_lt (g u).isLt
    have hv : (gv v).val = (g v).val := ZMod.val_natCast_of_lt (g v).isLt
    exact g.injective (Fin.ext (by rw [← hu, ← hv, heq]))
  let elen : Sym2 V → ℕ := Sym2.lift ⟨fun u v =>
      if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val,
    fun u v => by
      dsimp only
      by_cases h1 : (g u).val ≤ (g v).val <;> by_cases h2 : (g v).val ≤ (g u).val
      · have : (g u).val = (g v).val := le_antisymm h1 h2
        simp [this]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega⟩
  have helen_mk : ∀ u v : V, elen s(u, v) =
      if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val :=
    fun _ _ => rfl
  have hcard_ef : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have himg_sub : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) ⊆
      T.edgeFinset.image elen := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨u, v, huv, hdiff⟩ := hrho d
    refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
    rw [helen_mk, if_pos (by omega)]
    omega
  have hc_dom : ((Finset.univ : Finset (Fin n)).image (fun d => d.val + 1)).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have himg_eq : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) =
      T.edgeFinset.image elen := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    have h1 : (T.edgeFinset.image elen).card ≤ T.edgeFinset.card := Finset.card_image_le
    omega
  have himg_card : (T.edgeFinset.image elen).card = T.edgeFinset.card := by
    rw [← himg_eq, hc_dom, hcard_ef]
  have helen_inj : Set.InjOn elen (T.edgeFinset : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq himg_card
  have helen_le : ∀ a b : V, T.Adj a b → elen s(a, b) ≤ n := by
    intro a b hab
    have hmem : elen s(a, b) ∈ T.edgeFinset.image elen :=
      Finset.mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, rfl⟩
    rw [← himg_eq, Finset.mem_image] at hmem
    obtain ⟨d, _, hd⟩ := hmem
    have := d.isLt
    omega
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => E.symm (gv v + E i),
      fun u v heq => hgv_inj (add_right_cancel (E.symm.injective heq))⟩
  have hEf : ∀ i v, E (f i v) = gv v + E i := fun i v => E.apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      change (T.map (f i)).Adj x y at he1
      change (T.map (f j)).Adj x y at he2
      rw [map_adj] at he1 he2
      rcases he1 with ⟨u₁, v₁, he1_mem, hx1, hy1⟩
      rcases he2 with ⟨u₂, v₂, he2_mem, hx2, hy2⟩
      have hs : s(f i u₁, f i v₁) = s(f j u₂, f j v₂) := by
        rw [hx1, hy1, hx2, hy2]
      have hlt_ord : ∀ a b : V, T.Adj a b → (g a).val ≠ (g b).val := fun a b hab h =>
        T.ne_of_adj hab (g.injective (Fin.ext h))
      have hori : ∀ a b : V, T.Adj a b →
          ∃ a' b' : V, s(a, b) = s(a', b') ∧ T.Adj a' b' ∧ (g a').val < (g b').val := by
        intro a b hab
        rcases lt_or_gt_of_ne (hlt_ord a b hab) with hlt | hgt
        · exact ⟨a, b, rfl, hab, hlt⟩
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hgt⟩
      obtain ⟨a₁, b₁, hs1, hadj1, hlt1⟩ := hori u₁ v₁ he1_mem
      obtain ⟨a₂, b₂, hs2, hadj2, hlt2⟩ := hori u₂ v₂ he2_mem
      have hs' : s(f i a₁, f i b₁) = s(f j a₂, f j b₂) := by
        have h1 : s(f i u₁, f i v₁) = s(f i a₁, f i b₁) := by
          simpa only [Sym2.map_mk] using congrArg (Sym2.map (f i)) hs1
        have h2 : s(f j u₂, f j v₂) = s(f j a₂, f j b₂) := by
          simpa only [Sym2.map_mk] using congrArg (Sym2.map (f j)) hs2
        exact h1.symm.trans (hs.trans h2)
      let d₁ : ℕ := (g b₁).val - (g a₁).val
      let d₂ : ℕ := (g b₂).val - (g a₂).val
      have hd1_pos : 1 ≤ d₁ := by omega
      have hd1_le : d₁ ≤ n := by
        have h := helen_le a₁ b₁ hadj1
        rw [helen_mk, if_pos (le_of_lt hlt1)] at h
        exact h
      have hd2_pos : 1 ≤ d₂ := by omega
      have hd2_le : d₂ ≤ n := by
        have h := helen_le a₂ b₂ hadj2
        rw [helen_mk, if_pos (le_of_lt hlt2)] at h
        exact h
      have hdiff1 : gv b₁ - gv a₁ = (d₁ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₁]
        rw [← Nat.cast_sub (le_of_lt hlt1)]
      have hdiff2 : gv b₂ - gv a₂ = (d₂ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₂]
        rw [← Nat.cast_sub (le_of_lt hlt2)]
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hEa : gv a₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E hb
        have hdeq : (d₁ : ZMod (2 * n + 1)) = (d₂ : ZMod (2 * n + 1)) := by
          rw [← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ = (gv b₁ + E i) - (gv a₁ + E i) := by abel
            _ = (gv b₂ + E j) - (gv a₂ + E j) := by rw [hEa, hEb]
            _ = gv b₂ - gv a₂ := by abel
        have hd_nat : d₁ = d₂ := by
          have hv1 : ((d₁ : ZMod (2 * n + 1))).val = d₁ := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((d₂ : ZMod (2 * n + 1))).val = d₂ := ZMod.val_natCast_of_lt (by omega)
          rw [← hv1, ← hv2, hdeq]
        have hel_eq : elen s(a₁, b₁) = elen s(a₂, b₂) := by
          rw [helen_mk, helen_mk, if_pos (le_of_lt hlt1), if_pos (le_of_lt hlt2)]
          exact hd_nat
        have hedge_eq : s(a₁, b₁) = s(a₂, b₂) :=
          helen_inj (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj1))
            (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj2)) hel_eq
        rw [Sym2.eq_iff] at hedge_eq
        rcases hedge_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij (E.injective (add_left_cancel hEa))
        · omega
      · have hEa : gv a₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E hb
        have hsum0 : ((d₁ + d₂ : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, ← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ + (gv b₂ - gv a₂)
              = (gv b₁ + E i) - (gv a₁ + E i) + ((gv b₂ + E j) - (gv a₂ + E j)) := by abel
            _ = (gv a₂ + E j) - (gv b₂ + E j) + ((gv b₂ + E j) - (gv a₂ + E j)) := by rw [hEa, hEb]
            _ = 0 := by abel
        have hval := congrArg ZMod.val hsum0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
  · ext x y
    simp only [iSup_adj, map_adj, top_adj]
    constructor
    · rintro ⟨i, u, v, huv, rfl, rfl⟩
      exact fun heq => T.ne_of_adj huv ((f i).injective heq)
    · intro hxy
      let d : ZMod (2 * n + 1) := E y - E x
      have hd_ne : d ≠ 0 := fun h => hxy (E.injective (sub_eq_zero.mp h).symm)
      have hd_pos : 0 < d.val := by
        by_contra h
        exact hd_ne ((ZMod.val_eq_zero d).mp (by omega))
      have hd_lt : d.val < 2 * n + 1 := d.val_lt
      by_cases hle : d.val ≤ n
      · obtain ⟨u, v, huv, hdiff⟩ := hrho ⟨d.val - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E x - gv u)
        refine ⟨i, u, v, huv, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have : (g v).val - (g u).val = d.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          calc gv v + (E x - gv u) = (gv v - gv u) + E x := by abel
            _ = (E y - E x) + E x := by rw [hgv_diff]
            _ = E y := by abel
      · let d' : ℕ := 2 * n + 1 - d.val
        have hd'_pos : 1 ≤ d' := by omega
        have hd'_le : d' ≤ n := by omega
        obtain ⟨u, v, huv, hdiff⟩ := hrho ⟨d' - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E y - gv u)
        refine ⟨i, v, u, huv.symm, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = -d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have h1 : (g v).val - (g u).val = d' := by omega
            rw [h1]
            have hsum : ((d' + d.val : ℕ) : ZMod (2 * n + 1)) = 0 := by
              rw [show d' + d.val = 2 * n + 1 by omega]
              exact ZMod.natCast_self (2 * n + 1)
            rw [Nat.cast_add, ZMod.natCast_zmod_val] at hsum
            exact eq_neg_of_add_eq_zero_left hsum
          calc gv v + (E y - gv u) = (gv v - gv u) + E y := by abel
            _ = -(E y - E x) + E y := by rw [hgv_diff]
            _ = E x := by abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel

/-- Every tree of radius at most 3 admits a rho-labeling via graceful labeling of its
radius-2 core and monotone leaf extension. -/
private theorem radius3_rho {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (c : V) (hc : ∀ v : V, T.dist c v ≤ 3)
    (n : ℕ) (hn : T.edgeSet.ncard = n) :
    ∃ g : V ↪ Fin (2 * n + 1),
      ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
  let V' : Type := {v : V // T.dist c v ≤ 2}
  let T' : SimpleGraph V' := T.comap Subtype.val
  let c' : V' := ⟨c, by simp⟩
  have hT'_dist : ∀ u : V', T'.Reachable c' u ∧ T'.dist c' u ≤ 2 := by
    rintro ⟨u0, hu2⟩
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist c u0
    cases w with
    | nil =>
      have heq : c' = ⟨c, hu2⟩ := Subtype.ext rfl
      rw [← heq]
      exact ⟨Reachable.refl _, by simp⟩
    | cons h1 w1 =>
      cases w1 with
      | nil =>
        have h1' : T'.Adj c' ⟨u0, hu2⟩ := h1
        let w' : T'.Walk c' ⟨u0, hu2⟩ := Walk.cons h1' Walk.nil
        exact ⟨⟨w'⟩, le_trans (SimpleGraph.dist_le w') (by simp [w'])⟩
      | cons h2 w2 =>
        cases w2 with
        | nil =>
          rename_i x
          have hx : T.dist c x ≤ 2 := by
            have := SimpleGraph.dist_le (Walk.cons h1 Walk.nil)
            simp at this
            omega
          let x' : V' := ⟨x, hx⟩
          have h1' : T'.Adj c' x' := h1
          have h2' : T'.Adj x' ⟨u0, hu2⟩ := h2
          let w' : T'.Walk c' ⟨u0, hu2⟩ := Walk.cons h1' (Walk.cons h2' Walk.nil)
          exact ⟨⟨w'⟩, le_trans (SimpleGraph.dist_le w') (by simp [w'])⟩
        | cons h3 w3 =>
          simp only [Walk.length_cons] at hw
          omega
  have : Nonempty V' := ⟨c'⟩
  have hT'_conn : T'.Connected :=
    ⟨fun u v => (hT'_dist u).1.symm.trans (hT'_dist v).1⟩
  have hT'_acyc : T'.IsAcyclic := by
    intro u w hw
    let φ : T' →g T := ⟨Subtype.val, fun h => h⟩
    have hcyc : (w.map φ).IsCycle := by
      rw [Walk.isCycle_def] at hw ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def, Walk.edges_map]
        exact hw.1.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      · intro hnil
        exact hw.2.1 (by cases w with | nil => rfl | cons _ _ => cases hnil)
      · cases w with
        | nil => exact absurd rfl hw.2.1
        | cons _ p =>
          simp only [Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map] at hw ⊢
          exact hw.2.2.map Subtype.val_injective
    exact hT.isAcyclic (w.map φ) hcyc
  have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  obtain ⟨g0, hg0_inj, hg0_le, hg0_dist⟩ :=
    OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H2_R1.D4.radius2_dist T' hT'_tree c'
      (fun u => (hT'_dist u).2)
  let m : ℕ := T'.edgeFinset.card
  let L : Finset V := Finset.univ.filter (fun v => T.dist c v = 3)
  let r : ℕ := L.card
  have hcard_T : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have hV_card : Fintype.card V = n + 1 := by
    have := hT.card_edgeFinset
    omega
  have hV'_card : Fintype.card V' = m + 1 := by
    have := hT'_tree.card_edgeFinset
    dsimp only [m]
    omega
  have hmn : m + r = n := by
    have hpart : (Finset.univ.filter (fun v : V => T.dist c v ≤ 2)).card +
        (Finset.univ.filter (fun v : V => ¬ T.dist c v ≤ 2)).card = Fintype.card V := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have h1 : (Finset.univ.filter (fun v : V => T.dist c v ≤ 2)).card = Fintype.card V' :=
      (Fintype.card_subtype (fun v : V => T.dist c v ≤ 2)).symm
    have h2 : Finset.univ.filter (fun v : V => ¬ T.dist c v ≤ 2) = L := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
      have := hc v
      omega
    rw [h1, h2] at hpart
    dsimp only [r]
    omega
  -- Every vertex at distance 3 from c has a neighbor in V'
  have hpar_ex : ∀ ℓ : ↥L, ∃ u : V', T.Adj u.1 ℓ.1 := by
    rintro ⟨ℓ0, hℓL⟩
    have hℓ3 : T.dist c ℓ0 = 3 := (Finset.mem_filter.mp hℓL).2
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist c ℓ0
    rw [hℓ3] at hw
    cases w with
    | nil => simp at hw
    | cons h1 w1 =>
      cases w1 with
      | nil => simp at hw
      | cons h2 w2 =>
        cases w2 with
        | nil => simp at hw
        | cons h3 w3 =>
          cases w3 with
          | nil =>
            rename_i x y
            have hy : T.dist c y ≤ 2 := by
              have := SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
              simpa using this
            exact ⟨⟨y, hy⟩, h3⟩
          | cons h4 w4 =>
            simp only [Walk.length_cons] at hw
            omega
  let parent : ↥L → V' := fun ℓ => (hpar_ex ℓ).choose
  have hparent_adj : ∀ ℓ : ↥L, T.Adj (parent ℓ).1 ℓ.1 := fun ℓ => (hpar_ex ℓ).choose_spec
  -- Sort L in nondecreasing order of g0 (parent ℓ)
  let eL : Fin r ≃ ↥L := L.equivFin.symm
  let key : Fin r → ℕ := fun i => g0 (parent (eL i))
  let τ : Equiv.Perm (Fin r) := Tuple.sort key
  let σ : Fin r ≃ ↥L := τ.trans eL
  have hσ_mono : Monotone (fun i : Fin r => g0 (parent (σ i))) := Tuple.monotone_sort key
  let fVal : V → ℕ := fun v =>
    if h : T.dist c v ≤ 2 then
      g0 ⟨v, h⟩
    else
      have hvL : v ∈ L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        have := hc v
        omega
      g0 (parent ⟨v, hvL⟩) + (m + 1 + (σ.symm ⟨v, hvL⟩).val)
  have hfVal_le2 : ∀ (v : V) (h : T.dist c v ≤ 2), fVal v = g0 ⟨v, h⟩ := by
    intro v h
    simp only [fVal, dif_pos h]
  have hfVal_L : ∀ (ℓ : ↥L), fVal ℓ.1 = g0 (parent ℓ) + (m + 1 + (σ.symm ℓ).val) := by
    intro ℓ
    have hnot : ¬ T.dist c ℓ.1 ≤ 2 := by
      have := (Finset.mem_filter.mp ℓ.2).2
      omega
    simp only [fVal, dif_neg hnot]
  have hfVal_lt : ∀ v : V, fVal v < 2 * n + 1 := by
    intro v
    by_cases h : T.dist c v ≤ 2
    · rw [hfVal_le2 v h]
      have := hg0_le ⟨v, h⟩
      dsimp only [m] at hmn ⊢
      omega
    · have hvL : v ∈ L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        have := hc v
        omega
      have hf := hfVal_L ⟨v, hvL⟩
      have h1 := hg0_le (parent ⟨v, hvL⟩)
      have h2 := (σ.symm ⟨v, hvL⟩).isLt
      dsimp only [m] at hf hmn ⊢
      omega
  have hfVal_inj : Function.Injective fVal := by
    intro u v heq
    by_cases hu : T.dist c u ≤ 2 <;> by_cases hv : T.dist c v ≤ 2
    · rw [hfVal_le2 u hu, hfVal_le2 v hv] at heq
      exact congrArg Subtype.val (hg0_inj heq)
    · have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by have := hc v; omega⟩
      rw [hfVal_le2 u hu, hfVal_L ⟨v, hvL⟩] at heq
      have h1 := hg0_le ⟨u, hu⟩
      dsimp only [m] at heq
      omega
    · have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by have := hc u; omega⟩
      rw [hfVal_L ⟨u, huL⟩, hfVal_le2 v hv] at heq
      have h1 := hg0_le ⟨v, hv⟩
      dsimp only [m] at heq
      omega
    · have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by have := hc u; omega⟩
      have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by have := hc v; omega⟩
      let lu : ↥L := ⟨u, huL⟩
      let lv : ↥L := ⟨v, hvL⟩
      let iu : Fin r := σ.symm lu
      let iv : Fin r := σ.symm lv
      have hfu : fVal u = g0 (parent (σ iu)) + (m + 1 + iu.val) := by
        simpa only [iu, Equiv.apply_symm_apply] using hfVal_L lu
      have hfv : fVal v = g0 (parent (σ iv)) + (m + 1 + iv.val) := by
        simpa only [iv, Equiv.apply_symm_apply] using hfVal_L lv
      rw [hfu, hfv] at heq
      have hi_eq : iu = iv := by
        rcases lt_trichotomy iu.val iv.val with hlt | hval | hgt
        · have hm : g0 (parent (σ iu)) ≤ g0 (parent (σ iv)) := hσ_mono (show iu ≤ iv from le_of_lt hlt)
          omega
        · exact Fin.ext hval
        · have hm : g0 (parent (σ iv)) ≤ g0 (parent (σ iu)) := hσ_mono (show iv ≤ iu from le_of_lt hgt)
          omega
      have hlu : lu = lv := σ.symm.injective hi_eq
      exact congrArg Subtype.val hlu
  let g : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨fVal v, hfVal_lt v⟩, fun u v h => hfVal_inj (congrArg Fin.val h)⟩
  refine ⟨g, fun d => ?_⟩
  by_cases hd : d.val + 1 ≤ m
  · obtain ⟨x, y, hxy, hdist⟩ := hg0_dist (d.val + 1) (Finset.mem_Icc.mpr ⟨by omega, hd⟩)
    rw [Nat.dist] at hdist
    have hxyT : T.Adj x.1 y.1 := hxy
    have hgx : (g x.1).val = g0 x := hfVal_le2 x.1 x.2
    have hgy : (g y.1).val = g0 y := hfVal_le2 y.1 y.2
    by_cases hle : g0 x ≤ g0 y
    · refine ⟨x.1, y.1, hxyT, ?_⟩
      rw [hgx, hgy]
      omega
    · refine ⟨y.1, x.1, hxyT.symm, ?_⟩
      rw [hgx, hgy]
      omega
  · let t : ℕ := d.val - m
    have ht : t < r := by
      have := d.isLt
      omega
    let i : Fin r := ⟨t, ht⟩
    let ℓ : ↥L := σ i
    let u : V' := parent ℓ
    refine ⟨u.1, ℓ.1, hparent_adj ℓ, ?_⟩
    change fVal u.1 + (d.val + 1) = fVal ℓ.1
    have hfu : fVal u.1 = g0 u := hfVal_le2 u.1 u.2
    rw [hfu, hfVal_L ℓ]
    have hsym : (σ.symm ℓ).val = t := by
      dsimp only [ℓ, i]
      rw [Equiv.symm_apply_apply]
    rw [hsym]
    dsimp only [u, t]
    omega

end OMA.Proof_Ringel_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro V _ T hT _ _ hr3 _ n _ hn
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := hr3
  obtain ⟨g, hrho⟩ := OMA.Proof_Ringel_R2_H2_R1_H2_R1_H1.radius3_rho T hT c hc n hn
  exact OMA.Proof_Ringel_R2_H2_R1_H2_R1_H1.rho_implies_ringel T n hn g hrho
