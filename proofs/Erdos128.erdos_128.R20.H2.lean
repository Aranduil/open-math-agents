-- Credit: @GusEllerm
import OMAReductions.R_Erdos128_erdos_128_R20

open Finset SimpleGraph
open scoped Classical

namespace Erdos128R20H2Proof

private noncomputable def quad {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℚ) : ℚ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0

private lemma two_mul_induce_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (2 * (G.induce (S : Set V)).edgeSet.ncard : ℚ) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℚ) else 0 := by
  have hnat : 2 * (G.induce (S : Set V)).edgeSet.ncard =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
    have h1 : (G.induce (S : Set V)).edgeSet.ncard =
        (G.induce (S : Set V)).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ S, if G.Adj u v then 1 else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [SimpleGraph.degree]
    have hcard : ((G.induce (S : Set V)).neighborFinset u).card =
        (S.filter (fun v => G.Adj u.1 v)).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
        exact Finset.mem_filter.mpr ⟨w.2, hw⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv
        obtain ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
        exact ⟨⟨v, hvS⟩, by simp [SimpleGraph.mem_neighborFinset, hadj], rfl⟩
    rw [hcard, Finset.card_filter]
  have hcast := congrArg (fun n : ℕ => (n : ℚ)) hnat
  push_cast at hcast
  exact hcast

private lemma quad_indicator {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    quad G (fun v => if v ∈ S then 1 else 0) =
      (2 * (G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  rw [two_mul_induce_edges, quad]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      simp [hu, hv]
    · intro v _ hv; simp [hv]
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hu]

private lemma quad_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {w₁ w₂ : V → ℚ}
    (h0 : ∀ v, 0 ≤ w₁ v) (hle : ∀ v, w₁ v ≤ w₂ v) :
    quad G w₁ ≤ quad G w₂ := by
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  split_ifs
  · exact mul_le_mul (hle u) (hle v) (h0 v) (le_trans (h0 u) (hle u))
  · exact le_rfl

private lemma trim_weights {V : Type*} [Fintype V] (w : V → ℚ)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (k : ℕ) (hk : (k : ℚ) ≤ ∑ v, w v) :
    ∃ w' : V → ℚ, (∀ v, 0 ≤ w' v ∧ w' v ≤ w v) ∧ ∑ v, w' v = (k : ℚ) := by
  suffices h : ∀ n : ℕ, ∀ w : V → ℚ,
      (Finset.univ.filter fun v => 0 < w v).card = n →
      (∀ v, 0 ≤ w v ∧ w v ≤ 1) → (k : ℚ) ≤ ∑ v, w v →
      ∃ w' : V → ℚ, (∀ v, 0 ≤ w' v ∧ w' v ≤ w v) ∧ ∑ v, w' v = (k : ℚ) from
    h _ w rfl hw hk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn hw hk
    by_cases heq : ∑ v, w v = (k : ℚ)
    · exact ⟨w, fun v => ⟨(hw v).1, le_rfl⟩, heq⟩
    · have hlt : (k : ℚ) < ∑ v, w v := lt_of_le_of_ne hk (Ne.symm heq)
      have hpos_sum : 0 < ∑ v, w v := lt_of_le_of_lt (Nat.cast_nonneg k) hlt
      have hex : ∃ u : V, 0 < w u := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ v, w v ≤ 0 := Finset.sum_nonpos fun v _ => hall v
        linarith
      obtain ⟨u, hu⟩ := hex
      set δ := min (w u) (∑ v, w v - (k : ℚ))
      have hδpos : 0 < δ := lt_min hu (sub_pos.mpr hlt)
      have hδle_u : δ ≤ w u := min_le_left _ _
      have hδle_ex : δ ≤ ∑ v, w v - (k : ℚ) := min_le_right _ _
      let w1 : V → ℚ := fun x => if x = u then w u - δ else w x
      have hw1_le : ∀ x, 0 ≤ w1 x ∧ w1 x ≤ w x := by
        intro x
        dsimp only [w1]
        split_ifs with hxu
        · subst hxu; exact ⟨by linarith, by linarith⟩
        · exact ⟨(hw x).1, le_rfl⟩
      have hsum1 : ∑ x, w1 x = ∑ x, w x - δ := by
        have h1 : ∑ x, w1 x = w1 u + ∑ x ∈ Finset.univ.erase u, w1 x :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
        have h2 : ∑ x, w x = w u + ∑ x ∈ Finset.univ.erase u, w x :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
        have h3 : ∑ x ∈ Finset.univ.erase u, w1 x = ∑ x ∈ Finset.univ.erase u, w x :=
          Finset.sum_congr rfl fun x hx => by simp [w1, (Finset.mem_erase.mp hx).1]
        rw [h1, h2, h3]
        simp only [w1, ↓reduceIte]
        ring
      by_cases hhit : w u ≤ ∑ v, w v - (k : ℚ)
      · have hδeq : δ = w u := min_eq_left hhit
        have hsub : (Finset.univ.filter fun v => 0 < w1 v) ⊂
            (Finset.univ.filter fun v => 0 < w v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heqS => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact lt_of_lt_of_le hx (hw1_le x).2
          · have hu_in : u ∈ Finset.univ.filter fun v => 0 < w v := by simp [hu]
            rw [← heqS] at hu_in
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w1, ↓reduceIte, hδeq, sub_self,
              lt_self_iff_false] at hu_in
        have hcard_lt : (Finset.univ.filter fun v => 0 < w1 v).card < n :=
          hn ▸ Finset.card_lt_card hsub
        obtain ⟨w', hw'1, hw'sum⟩ := ih _ hcard_lt w1 rfl
          (fun x => ⟨(hw1_le x).1, le_trans (hw1_le x).2 (hw x).2⟩) (by linarith)
        exact ⟨w', fun x => ⟨(hw'1 x).1, le_trans (hw'1 x).2 (hw1_le x).2⟩, hw'sum⟩
      · have hδeq : δ = ∑ v, w v - (k : ℚ) := min_eq_right (le_of_not_ge hhit)
        exact ⟨w1, hw1_le, by linarith⟩

private lemma round_weights {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℚ)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (k : ℕ) (hsum : ∑ v, w v = (k : ℚ)) :
    ∃ S : Finset V, S.card = k ∧ (2 * (G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤ quad G w := by
  suffices h : ∀ n : ℕ, ∀ w : V → ℚ,
      (Finset.univ.filter fun v => 0 < w v ∧ w v < 1).card = n →
      (∀ v, 0 ≤ w v ∧ w v ≤ 1) → ∑ v, w v = (k : ℚ) →
      ∃ S : Finset V, S.card = k ∧ (2 * (G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤ quad G w from
    h _ w rfl hw hsum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn hw hsum
    set F := Finset.univ.filter fun v => 0 < w v ∧ w v < 1
    by_cases h0 : n = 0
    · have hFempty : F = ∅ := Finset.card_eq_zero.mp (hn.trans h0)
      have h01 : ∀ v, w v = 0 ∨ w v = 1 := by
        intro v
        have hv : v ∉ F := by simp [hFempty]
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hv
        rcases hv with hle | hge
        · exact Or.inl (le_antisymm hle (hw v).1)
        · exact Or.inr (le_antisymm (hw v).2 hge)
      let S := Finset.univ.filter fun v => w v = 1
      have hw_ind : w = fun v => if v ∈ S then 1 else 0 := by
        funext v
        rcases h01 v with hv | hv
        · simp [S, hv]
        · simp [S, hv]
      have hScard : S.card = k := by
        have h1 : ∑ v : V, w v = (S.card : ℚ) := by
          rw [hw_ind]
          simp
        exact_mod_cast (h1.symm.trans hsum)
      refine ⟨S, hScard, ?_⟩
      rw [hw_ind, quad_indicator]
    · by_cases h1 : n = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hn.trans h1)
        have huF : u ∈ F := by simp [hu]
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at huF
        have hother : ∀ x ∈ Finset.univ.erase u, w x = 0 ∨ w x = 1 := by
          intro x hx
          have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
          have hxF : x ∉ F := by simp [hu, hxu]
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hxF
          rcases hxF with hle | hge
          · exact Or.inl (le_antisymm hle (hw x).1)
          · exact Or.inr (le_antisymm (hw x).2 hge)
        let T := (Finset.univ.erase u).filter fun x => w x = 1
        have hsum_erase : ∑ x ∈ Finset.univ.erase u, w x = (T.card : ℚ) := by
          have hEq : ∑ x ∈ Finset.univ.erase u, w x =
              ∑ x ∈ Finset.univ.erase u, if w x = 1 then (1 : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rcases hother x hx with hwx | hwx <;> simp [hwx]
          rw [hEq, Finset.sum_boole]
        have hsum_split : w u + (T.card : ℚ) = (k : ℚ) := by
          rw [← hsum_erase, Finset.add_sum_erase _ _ (Finset.mem_univ u), hsum]
        rcases le_or_gt k T.card with hle | hlt
        · have : (k : ℚ) ≤ (T.card : ℚ) := by exact_mod_cast hle
          linarith
        · have : (T.card : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hlt
          linarith
      · have hge2 : 1 < F.card := by omega
        obtain ⟨u, huF, v, hvF, huv⟩ := Finset.one_lt_card.mp hge2
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at huF hvF
        set d1 := min (1 - w u) (w v)
        set d2 := min (w u) (1 - w v)
        have hd1 : 0 < d1 := lt_min (by linarith) hvF.1
        have hd2 : 0 < d2 := lt_min huF.1 (by linarith)
        let upd : ℚ → V → ℚ := fun t x => if x = u then w u + t else if x = v then w v - t else w x
        have hconcave : d2 * quad G (upd d1) + d1 * quad G (upd (-d2)) ≤ (d1 + d2) * quad G w := by
          simp only [quad, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hadj : G.Adj x y
          · simp only [hadj, ↓reduceIte, upd]
            by_cases hxu : x = u
            · subst hxu
              by_cases hyv : y = v
              · subst hyv
                simp only [↓reduceIte, huv.symm]
                have hprod : 0 ≤ d1 * d2 * (d1 + d2) := by positivity
                nlinarith
              · have hyu : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hadj)
                simp only [↓reduceIte, hyu, hyv]
                linarith
            · by_cases hxv : x = v
              · subst hxv
                by_cases hyu : y = u
                · subst hyu
                  simp only [↓reduceIte, huv.symm]
                  have hprod : 0 ≤ d1 * d2 * (d1 + d2) := by positivity
                  nlinarith
                · have hyv : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hadj)
                  simp only [↓reduceIte, hyu, hyv, huv.symm]
                  linarith
              · by_cases hyu : y = u
                · subst hyu
                  simp only [↓reduceIte, hxu, hxv]
                  linarith
                · by_cases hyv : y = v
                  · subst hyv
                    simp only [↓reduceIte, hxu, hxv, hyu]
                    linarith
                  · simp only [↓reduceIte, hxu, hxv, hyu, hyv]
                    linarith
          · simp [hadj]
        have hbranch : quad G (upd d1) ≤ quad G w ∨ quad G (upd (-d2)) ≤ quad G w := by
          by_contra hboth
          push Not at hboth
          nlinarith
        have hupd_sum : ∀ t : ℚ, ∑ x : V, upd t x = (k : ℚ) := by
          intro t
          rw [← hsum]
          have h1 : ∑ x : V, upd t x = upd t u + ∑ x ∈ Finset.univ.erase u, upd t x :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
          have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          have h2 : ∑ x ∈ Finset.univ.erase u, upd t x =
              upd t v + ∑ x ∈ (Finset.univ.erase u).erase v, upd t x :=
            (Finset.add_sum_erase _ _ hv_er).symm
          have h1' : ∑ x : V, w x = w u + ∑ x ∈ Finset.univ.erase u, w x :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
          have h2' : ∑ x ∈ Finset.univ.erase u, w x =
              w v + ∑ x ∈ (Finset.univ.erase u).erase v, w x :=
            (Finset.add_sum_erase _ _ hv_er).symm
          have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, upd t x =
              ∑ x ∈ (Finset.univ.erase u).erase v, w x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [upd, hxu, hxv]
          rw [h1, h2, h1', h2', hrest]
          simp only [upd, ↓reduceIte, huv.symm]
          ring
        rcases hbranch with hq1 | hq2
        · have hw1 : ∀ x, 0 ≤ upd d1 x ∧ upd d1 x ≤ 1 := by
            intro x
            dsimp only [upd]
            have hle1 : d1 ≤ 1 - w u := min_le_left _ _
            have hle2 : d1 ≤ w v := min_le_right _ _
            split_ifs
            · exact ⟨by linarith, by linarith⟩
            · exact ⟨by linarith, by linarith⟩
            · exact hw x
          have hsub : (Finset.univ.filter fun x => 0 < upd d1 x ∧ upd d1 x < 1) ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hx ⊢
              by_cases hxu : x = u
              · subst hxu; exact huF
              · by_cases hxv : x = v
                · subst hxv; exact hvF
                · simp only [upd, hxu, hxv, ↓reduceIte] at hx; exact hx
            · rcases le_total (1 - w u) (w v) with hle | hle
              · have hd1eq : d1 = 1 - w u := min_eq_left hle
                have : u ∈ Finset.univ.filter fun x => 0 < upd d1 x ∧ upd d1 x < 1 := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huF⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, upd, ↓reduceIte, hd1eq] at this
                linarith
              · have hd1eq : d1 = w v := min_eq_right hle
                have : v ∈ Finset.univ.filter fun x => 0 < upd d1 x ∧ upd d1 x < 1 := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvF⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, upd, huv.symm, ↓reduceIte, hd1eq] at this
                linarith
          have hlt : (Finset.univ.filter fun x => 0 < upd d1 x ∧ upd d1 x < 1).card < n :=
            hn ▸ Finset.card_lt_card hsub
          obtain ⟨S, hSc, hSq⟩ := ih _ hlt (upd d1) rfl hw1 (hupd_sum d1)
          exact ⟨S, hSc, le_trans hSq hq1⟩
        · have hw2 : ∀ x, 0 ≤ upd (-d2) x ∧ upd (-d2) x ≤ 1 := by
            intro x
            dsimp only [upd]
            have hle1 : d2 ≤ w u := min_le_left _ _
            have hle2 : d2 ≤ 1 - w v := min_le_right _ _
            split_ifs
            · exact ⟨by linarith, by linarith⟩
            · exact ⟨by linarith, by linarith⟩
            · exact hw x
          have hsub : (Finset.univ.filter fun x => 0 < upd (-d2) x ∧ upd (-d2) x < 1) ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hx ⊢
              by_cases hxu : x = u
              · subst hxu; exact huF
              · by_cases hxv : x = v
                · subst hxv; exact hvF
                · simp only [upd, hxu, hxv, ↓reduceIte] at hx; exact hx
            · rcases le_total (w u) (1 - w v) with hle | hle
              · have hd2eq : d2 = w u := min_eq_left hle
                have : u ∈ Finset.univ.filter fun x => 0 < upd (-d2) x ∧ upd (-d2) x < 1 := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huF⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, upd, ↓reduceIte, hd2eq] at this
                linarith
              · have hd2eq : d2 = 1 - w v := min_eq_right hle
                have : v ∈ Finset.univ.filter fun x => 0 < upd (-d2) x ∧ upd (-d2) x < 1 := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvF⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, upd, huv.symm, ↓reduceIte, hd2eq] at this
                linarith
          have hlt : (Finset.univ.filter fun x => 0 < upd (-d2) x ∧ upd (-d2) x < 1).card < n :=
            hn ▸ Finset.card_lt_card hsub
          obtain ⟨S, hSc, hSq⟩ := ih _ hlt (upd (-d2)) rfl hw2 (hupd_sum (-d2))
          exact ⟨S, hSc, le_trans hSq hq2⟩

private lemma lossless_rounding {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℚ)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (k : ℕ) (hk : (k : ℚ) ≤ ∑ v, w v) :
    ∃ S : Finset V, S.card = k ∧ (2 * (G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤ quad G w := by
  obtain ⟨w', hw', hsum'⟩ := trim_weights w hw k hk
  obtain ⟨S, hSc, hSq⟩ := round_weights G w' (fun v => ⟨(hw' v).1, le_trans (hw' v).2 (hw v).2⟩) k hsum'
  exact ⟨S, hSc, le_trans hSq (quad_mono G (fun v => (hw' v).1) (fun v => (hw' v).2))⟩

private lemma not_triangle {V : Type*} {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {u v x : V} (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x) : False := by
  have hcl : G.IsNClique 3 {u, v, x} := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact hux
      · exact huv.symm
      · exact absurd rfl hab
      · exact hvx
      · exact hux.symm
      · exact hvx.symm
      · exact absurd rfl hab
    · have hne1 : u ≠ v := G.ne_of_adj huv
      have hne2 : u ≠ x := G.ne_of_adj hux
      have hne3 : v ≠ x := G.ne_of_adj hvx
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  exact htri {u, v, x} hcl

private lemma sq_sum_le_card_mul_sum_sq_rat {V : Type*} (W : Finset V) (f : V → ℚ) :
    (∑ u ∈ W, f u) ^ 2 ≤ (W.card : ℚ) * ∑ u ∈ W, f u ^ 2 := by
  have h0 : 0 ≤ ∑ u ∈ W, ∑ v ∈ W, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ u ∈ W, ∑ v ∈ W, (f u - f v) ^ 2 =
      2 * ((W.card : ℚ) * ∑ u ∈ W, f u ^ 2) - 2 * (∑ u ∈ W, f u) ^ 2 := by
    have h1 : ∀ u ∈ W, ∑ v ∈ W, (f u - f v) ^ 2 =
        (W.card : ℚ) * f u ^ 2 - 2 * f u * (∑ v ∈ W, f v) + ∑ v ∈ W, f v ^ 2 := by
      intro u _
      have hsub : ∀ v : V, (f u - f v) ^ 2 = f u ^ 2 + (-2 * f u * f v) + f v ^ 2 := fun v => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma mantel_ordered {V : Type*} (G : SimpleGraph V) (htri : G.CliqueFree 3)
    (W : Finset V) :
    2 * (∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then (1 : ℚ) else 0) ≤ (W.card : ℚ) ^ 2 := by
  let deg : V → ℚ := fun u => ((W.filter (G.Adj u)).card : ℚ)
  set E2 : ℚ := ∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then (1 : ℚ) else 0
  have hdeg_sum : ∑ u ∈ W, deg u = E2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [deg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hdeg_edge : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → deg u + deg v ≤ (W.card : ℚ) := by
    intro u _ v _ huv
    have hdisj : Disjoint (W.filter (G.Adj u)) (W.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_triangle htri huv (Finset.mem_filter.mp hxu).2 (Finset.mem_filter.mp hxv).2
    have hsub : (W.filter (G.Adj u)) ∪ (W.filter (G.Adj v)) ⊆ W :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard : (W.filter (G.Adj u)).card + (W.filter (G.Adj v)).card ≤ W.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    dsimp only [deg]
    exact_mod_cast hcard
  have hsum_deg2 : 2 * ∑ u ∈ W, deg u ^ 2 ≤ E2 * (W.card : ℚ) := by
    have h1 : ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then deg u + deg v else 0) ≤
        ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then (W.card : ℚ) else 0) := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      split_ifs with h
      · exact hdeg_edge u hu v hv h
      · exact le_rfl
    have hrhs : ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then (W.card : ℚ) else 0) = E2 * (W.card : ℚ) := by
      simp only [E2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hlhs : ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then deg u + deg v else 0) =
        2 * ∑ u ∈ W, deg u ^ 2 := by
      have hsplit : ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then deg u + deg v else 0) =
          (∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then deg u else 0) +
          (∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then deg v else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      have hpart1 : ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then deg u else 0) = ∑ u ∈ W, deg u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hinner : ∑ v ∈ W, (if G.Adj u v then deg u else 0) =
            (∑ v ∈ W, if G.Adj u v then (1 : ℚ) else 0) * deg u := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        have hdu : (∑ v ∈ W, if G.Adj u v then (1 : ℚ) else 0) = deg u := by
          simp only [deg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [hinner, hdu, sq]
      have hpart2 : ∑ u ∈ W, ∑ v ∈ W, (if G.Adj u v then deg v else 0) = ∑ u ∈ W, deg u ^ 2 := by
        rw [Finset.sum_comm]
        have hsym : ∑ v ∈ W, ∑ u ∈ W, (if G.Adj u v then deg v else 0) =
            ∑ v ∈ W, ∑ u ∈ W, (if G.Adj v u then deg v else 0) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp only [G.adj_comm]
        rw [hsym, hpart1]
      rw [hsplit, hpart1, hpart2]; ring
    linarith
  have hcs : E2 ^ 2 ≤ (W.card : ℚ) * ∑ u ∈ W, deg u ^ 2 := by
    rw [← hdeg_sum]
    exact sq_sum_le_card_mul_sum_sq_rat W deg
  have hE2_nonneg : 0 ≤ E2 := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs <;> norm_num
  have hW_nonneg : (0 : ℚ) ≤ (W.card : ℚ) := Nat.cast_nonneg _
  have hcomb : 2 * E2 ^ 2 ≤ (W.card : ℚ) ^ 2 * E2 := by nlinarith
  by_cases hE0 : E2 = 0
  · rw [hE0]; linarith [sq_nonneg (W.card : ℚ)]
  · have hEpos : 0 < E2 := lt_of_le_of_ne hE2_nonneg (Ne.symm hE0)
    nlinarith

private lemma tf_incidence_ordered {V : Type*} (G : SimpleGraph V) (htri : G.CliqueFree 3)
    (u : V) (W : Finset V) :
    (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then (1 : ℚ) else 0) ≤
      2 * (W.card : ℚ) * ((W.filter (fun x => ¬ G.Adj u x)).card : ℚ) := by
  have hpt : ∀ x ∈ W, ∀ y ∈ W, (if G.Adj x y then (1 : ℚ) else 0) ≤
      (if ¬ G.Adj u x then (1 : ℚ) else 0) + (if ¬ G.Adj u y then (1 : ℚ) else 0) := by
    intro x _ y _
    by_cases hxy : G.Adj x y
    · by_cases hux : G.Adj u x
      · have huy : ¬ G.Adj u y := fun h => not_triangle htri hux h hxy
        simp [hxy, hux, huy]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  calc
    (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then (1 : ℚ) else 0)
      ≤ ∑ x ∈ W, ∑ y ∈ W, ((if ¬ G.Adj u x then (1 : ℚ) else 0) +
          (if ¬ G.Adj u y then (1 : ℚ) else 0)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
    _ = (∑ x ∈ W, ∑ _y ∈ W, if ¬ G.Adj u x then (1 : ℚ) else 0) +
        (∑ _x ∈ W, ∑ y ∈ W, if ¬ G.Adj u y then (1 : ℚ) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * (W.card : ℚ) * ((W.filter (fun x => ¬ G.Adj u x)).card : ℚ) := by
        have h1 : ∑ x ∈ W, (if ¬ G.Adj u x then (1 : ℚ) else 0) =
            ((W.filter (fun x => ¬ G.Adj u x)).card : ℚ) := by
          simp [Finset.card_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, h1]
        ring

private def alphaVal (a : Fin 5 → ℚ) (r s : ℚ) (k : Fin 5) (sgn : Bool) : ℚ :=
  if sgn then
    (s / 2 + r / 2 - a k / 2 - a (k + 1) - a (k + 3)) / s
  else
    (s / 2 + r / 2 - a k / 2 - a (k + 4) - a (k + 2)) / s

private def wVal (a : Fin 5 → ℚ) (r s : ℚ) (k : Fin 5) (sgn : Bool) (inO : Bool) (c : Fin 5) : ℚ :=
  match sgn, (c - k).val with
  | true, 0 => if inO then 1 / 2 else alphaVal a r s k true
  | true, 1 => 1
  | true, 3 => 1
  | false, 0 => if inO then 1 / 2 else alphaVal a r s k false
  | false, 2 => 1
  | false, 4 => 1
  | _, _ => 0

private def Wpair (a : Fin 5 → ℚ) (r s : ℚ) (b1 : Bool) (c1 : Fin 5) (b2 : Bool) (c2 : Fin 5) : ℚ :=
  ∑ k : Fin 5, (wVal a r s k false b1 c1 * wVal a r s k false b2 c2 +
                wVal a r s k true b1 c1 * wVal a r s k true b2 c2)

private lemma alphaVal_bounds (a : Fin 5 → ℚ) (r s : ℚ) (hs : 0 < s)
    (hsum : ∑ i : Fin 5, a i = r) (ha : ∀ i, 0 ≤ a i) (h54 : 5 * r ≤ 4 * s)
    (k : Fin 5) (sgn : Bool) :
    0 ≤ alphaVal a r s k sgn ∧ alphaVal a r s k sgn ≤ 1 := by
  have hsum5 : a k + a (k + 1) + a (k + 2) + a (k + 3) + a (k + 4) = r := by
    rw [← hsum]
    have hrot := Equiv.sum_comp (Equiv.addLeft k) a
    rw [← hrot, Fin.sum_univ_five]
    change a k + a (k + 1) + a (k + 2) + a (k + 3) + a (k + 4) =
      a (k + 0) + a (k + 1) + a (k + 2) + a (k + 3) + a (k + 4)
    rw [add_zero]
  cases sgn <;> simp only [alphaVal, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · exact div_nonneg (by linarith [ha k, ha (k + 1), ha (k + 3)]) hs.le
    · rw [div_le_one hs]
      linarith [ha k, ha (k + 2), ha (k + 4)]
  · constructor
    · exact div_nonneg (by linarith [ha k, ha (k + 2), ha (k + 4)]) hs.le
    · rw [div_le_one hs]
      linarith [ha k, ha (k + 1), ha (k + 3)]

private lemma wVal_bounds (a : Fin 5 → ℚ) (r s : ℚ) (hs : 0 < s)
    (hsum : ∑ i : Fin 5, a i = r) (ha : ∀ i, 0 ≤ a i) (h54 : 5 * r ≤ 4 * s)
    (k : Fin 5) (sgn inO : Bool) (c : Fin 5) :
    0 ≤ wVal a r s k sgn inO c ∧ wVal a r s k sgn inO c ≤ 1 := by
  have hα := alphaVal_bounds a r s hs hsum ha h54 k sgn
  unfold wVal
  generalize c - k = d
  cases sgn <;> fin_cases d <;> cases inO <;> simp only [] <;>
    first | exact hα | exact ⟨by norm_num, by norm_num⟩

private lemma Wpair_nonneg (a : Fin 5 → ℚ) (r s : ℚ) (hs : 0 < s)
    (hsum : ∑ i : Fin 5, a i = r) (ha : ∀ i, 0 ≤ a i) (h54 : 5 * r ≤ 4 * s)
    (b1 : Bool) (c1 : Fin 5) (b2 : Bool) (c2 : Fin 5) :
    0 ≤ Wpair a r s b1 c1 b2 c2 := by
  refine Finset.sum_nonneg fun k _ => add_nonneg ?_ ?_
  · exact mul_nonneg (wVal_bounds a r s hs hsum ha h54 k false b1 c1).1
      (wVal_bounds a r s hs hsum ha h54 k false b2 c2).1
  · exact mul_nonneg (wVal_bounds a r s hs hsum ha h54 k true b1 c1).1
      (wVal_bounds a r s hs hsum ha h54 k true b2 c2).1

private lemma sum_wVal_eq_half (a : Fin 5 → ℚ) (r s : ℚ) (hs : s ≠ 0)
    (k : Fin 5) (sgn : Bool) :
    (∑ c : Fin 5, (s * wVal a r s k sgn false c + a c * wVal a r s k sgn true c)) =
      (5 * s + r) / 2 := by
  have hrot := Equiv.sum_comp (Equiv.addLeft k)
    (fun c : Fin 5 => s * wVal a r s k sgn false c + a c * wVal a r s k sgn true c)
  rw [← hrot, Fin.sum_univ_five]
  change (s * wVal a r s k sgn false (k + 0) + a (k + 0) * wVal a r s k sgn true (k + 0)) +
    (s * wVal a r s k sgn false (k + 1) + a (k + 1) * wVal a r s k sgn true (k + 1)) +
    (s * wVal a r s k sgn false (k + 2) + a (k + 2) * wVal a r s k sgn true (k + 2)) +
    (s * wVal a r s k sgn false (k + 3) + a (k + 3) * wVal a r s k sgn true (k + 3)) +
    (s * wVal a r s k sgn false (k + 4) + a (k + 4) * wVal a r s k sgn true (k + 4)) =
    (5 * s + r) / 2
  have hd : ∀ d : Fin 5, (k + d) - k = d := fun d => add_sub_cancel_left k d
  simp only [wVal, hd, add_zero]
  cases sgn <;> simp only [alphaVal, Bool.false_eq_true, ↓reduceIte, Fin.val_one, Fin.val_two] <;>
    norm_num <;> field_simp <;> ring

private lemma Wpair_shift (a : Fin 5 → ℚ) (r s : ℚ) (b1 : Bool) (i : Fin 5) (b2 : Bool) (d : Fin 5) :
    Wpair a r s b1 i b2 (i + d) =
      ∑ t : Fin 5, (wVal a r s (i + t) false b1 i * wVal a r s (i + t) false b2 (i + d) +
                    wVal a r s (i + t) true b1 i * wVal a r s (i + t) true b2 (i + d)) := by
  unfold Wpair
  exact (Equiv.sum_comp (Equiv.addLeft i)
    (fun k => wVal a r s k false b1 i * wVal a r s k false b2 (i + d) +
              wVal a r s k true b1 i * wVal a r s k true b2 (i + d))).symm

private lemma sub_add_left_fin5 (i d t : Fin 5) : (i + d) - (i + t) = d - t := by
  fin_cases i <;> fin_cases d <;> fin_cases t <;> decide

private lemma sub_self_add_fin5 (i t : Fin 5) : i - (i + t) = -t := by
  fin_cases i <;> fin_cases t <;> decide

private lemma Wpair_f4 (a : Fin 5 → ℚ) (r s : ℚ) (hs : s ≠ 0) (i : Fin 5) :
    Wpair a r s false i true (i + 4) = (s + r / 2 - a i / 2 - a (i + 4) - a (i + 2)) / s := by
  rw [Wpair_shift, Fin.sum_univ_five]
  simp only [wVal, sub_self_add_fin5, sub_add_left_fin5]
  have h04 : ((4 : Fin 5) - 0).val = 4 := by decide
  have h14 : ((4 : Fin 5) - 1).val = 3 := by decide
  have h24 : ((4 : Fin 5) - 2).val = 2 := by decide
  have h34 : ((4 : Fin 5) - 3).val = 1 := by decide
  have h44 : ((4 : Fin 5) - 4).val = 0 := by decide
  have hn0 : (-(0 : Fin 5)).val = 0 := by decide
  have hn1 : (-(1 : Fin 5)).val = 4 := by decide
  have hn2 : (-(2 : Fin 5)).val = 3 := by decide
  have hn3 : (-(3 : Fin 5)).val = 2 := by decide
  have hn4 : (-(4 : Fin 5)).val = 1 := by decide
  simp only [h04, h14, h24, h34, h44, hn0, hn1, hn2, hn3, hn4, add_zero, alphaVal, Bool.false_eq_true, ↓reduceIte]
  field_simp; ring

private lemma Wpair_f1 (a : Fin 5 → ℚ) (r s : ℚ) (hs : s ≠ 0) (i : Fin 5) :
    Wpair a r s false i true (i + 1) = (s + r / 2 - a i / 2 - a (i + 1) - a (i + 3)) / s := by
  rw [Wpair_shift, Fin.sum_univ_five]
  simp only [wVal, sub_self_add_fin5, sub_add_left_fin5]
  have h01 : ((1 : Fin 5) - 0).val = 1 := by decide
  have h11 : ((1 : Fin 5) - 1).val = 0 := by decide
  have h21 : ((1 : Fin 5) - 2).val = 4 := by decide
  have h31 : ((1 : Fin 5) - 3).val = 3 := by decide
  have h41 : ((1 : Fin 5) - 4).val = 2 := by decide
  have hn0 : (-(0 : Fin 5)).val = 0 := by decide
  have hn1 : (-(1 : Fin 5)).val = 4 := by decide
  have hn2 : (-(2 : Fin 5)).val = 3 := by decide
  have hn3 : (-(3 : Fin 5)).val = 2 := by decide
  have hn4 : (-(4 : Fin 5)).val = 1 := by decide
  simp only [h01, h11, h21, h31, h41, hn0, hn1, hn2, hn3, hn4, add_zero, alphaVal, Bool.false_eq_true, ↓reduceIte]
  field_simp; ring

private lemma Wpair_symm (a : Fin 5 → ℚ) (r s : ℚ) (b1 : Bool) (c1 : Fin 5) (b2 : Bool) (c2 : Fin 5) :
    Wpair a r s b1 c1 b2 c2 = Wpair a r s b2 c2 b1 c1 := by
  unfold Wpair
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma Wpair_tt (a : Fin 5 → ℚ) (r s : ℚ) (i : Fin 5) :
    Wpair a r s true i true (i + 1) = 1 ∧
    Wpair a r s true i true (i + 4) = 1 ∧
    Wpair a r s true i true (i + 2) = 3 ∧
    Wpair a r s true i true (i + 3) = 3 ∧
    Wpair a r s true i true (i + 0) = 9 / 2 := by
  have hsub : ∀ x y : Fin 5, (x - y).val = (x.val + 5 - y.val) % 5 := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  have hneg : ∀ y : Fin 5, (-y).val = (5 - y.val) % 5 := by
    intro y; fin_cases y <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Wpair_shift, Fin.sum_univ_five]; simp only [wVal, sub_self_add_fin5, sub_add_left_fin5, ↓reduceIte, hsub, hneg]; norm_num
  · rw [Wpair_shift, Fin.sum_univ_five]; simp only [wVal, sub_self_add_fin5, sub_add_left_fin5, ↓reduceIte, hsub, hneg]; norm_num
  · rw [Wpair_shift, Fin.sum_univ_five]; simp only [wVal, sub_self_add_fin5, sub_add_left_fin5, ↓reduceIte, hsub, hneg]; norm_num
  · rw [Wpair_shift, Fin.sum_univ_five]; simp only [wVal, sub_self_add_fin5, sub_add_left_fin5, ↓reduceIte, hsub, hneg]; norm_num
  · rw [Wpair_shift, Fin.sum_univ_five]; simp only [wVal, sub_self_add_fin5, sub_add_left_fin5, ↓reduceIte, hsub, hneg]; norm_num

private lemma Wpair_ff1 (a : Fin 5 → ℚ) (r s : ℚ) (hs : s ≠ 0) (i : Fin 5) :
    Wpair a r s false i false (i + 1) =
      (s + r - a i / 2 - a (i + 1) / 2 - a (i + 1) - a (i + 3) - a i - a (i + 3)) / s := by
  rw [Wpair_shift, Fin.sum_univ_five]
  simp only [wVal, sub_self_add_fin5, sub_add_left_fin5]
  have h01 : ((1 : Fin 5) - 0).val = 1 := by decide
  have h11 : ((1 : Fin 5) - 1).val = 0 := by decide
  have h21 : ((1 : Fin 5) - 2).val = 4 := by decide
  have h31 : ((1 : Fin 5) - 3).val = 3 := by decide
  have h41 : ((1 : Fin 5) - 4).val = 2 := by decide
  have hn0 : (-(0 : Fin 5)).val = 0 := by decide
  have hn1 : (-(1 : Fin 5)).val = 4 := by decide
  have hn2 : (-(2 : Fin 5)).val = 3 := by decide
  have hn3 : (-(3 : Fin 5)).val = 2 := by decide
  have hn4 : (-(4 : Fin 5)).val = 1 := by decide
  simp only [h01, h11, h21, h31, h41, hn0, hn1, hn2, hn3, hn4, add_zero,
    alphaVal, Bool.false_eq_true, ↓reduceIte]
  have hi14 : (i + 1 : Fin 5) + 4 = i := by fin_cases i <;> decide
  have hi12 : (i + 1 : Fin 5) + 2 = i + 3 := by fin_cases i <;> decide
  rw [hi14, hi12]
  field_simp; ring

private lemma Wpair_ff4 (a : Fin 5 → ℚ) (r s : ℚ) (hs : s ≠ 0) (i : Fin 5) :
    Wpair a r s false i false (i + 4) =
      (s + r - a i / 2 - a (i + 4) / 2 - a (i + 4) - a (i + 2) - a i - a (i + 2)) / s := by
  have h : Wpair a r s false i false (i + 4) = Wpair a r s false (i + 4) false ((i + 4) + 1) := by
    rw [Wpair_symm]
    congr 1
    fin_cases i <;> decide
  rw [h, Wpair_ff1 a r s hs (i + 4)]
  have h1 : (i + 4 : Fin 5) + 1 = i := by fin_cases i <;> decide
  have h3 : (i + 4 : Fin 5) + 3 = i + 2 := by fin_cases i <;> decide
  rw [h1, h3]
  field_simp; ring

private lemma lawful_sum_identity (a : Fin 5 → ℚ) (r s : ℚ) (hs : s ≠ 0)
    (hsum : ∑ i : Fin 5, a i = r) :
    (∑ i : Fin 5,
      (Wpair a r s false i false (i + 1) * (s * s) +
       Wpair a r s false i false (i + 4) * (s * s) +
       Wpair a r s false i true (i + 1) * (s * a (i + 1)) +
       Wpair a r s false i true (i + 4) * (s * a (i + 4)) +
       Wpair a r s true (i + 1) false i * (a (i + 1) * s) +
       Wpair a r s true (i + 4) false i * (a (i + 4) * s) +
       Wpair a r s true i true (i + 1) * (a i * a (i + 1)) +
       Wpair a r s true i true (i + 4) * (a i * a (i + 4)))) =
    2 * (10 * (5 * s + r) ^ 2 / 50 - ∑ i : Fin 5, (a (i + 1) + a (i + 4) - 2 * r / 5) ^ 2) := by
  have hrew : ∀ i : Fin 5,
      (Wpair a r s false i false (i + 1) * (s * s) +
       Wpair a r s false i false (i + 4) * (s * s) +
       Wpair a r s false i true (i + 1) * (s * a (i + 1)) +
       Wpair a r s false i true (i + 4) * (s * a (i + 4)) +
       Wpair a r s true (i + 1) false i * (a (i + 1) * s) +
       Wpair a r s true (i + 4) false i * (a (i + 4) * s) +
       Wpair a r s true i true (i + 1) * (a i * a (i + 1)) +
       Wpair a r s true i true (i + 4) * (a i * a (i + 4))) =
      s * (2 * s + 2 * r - 3 * a i - 3 * a (i + 1) / 2 - 3 * a (i + 4) / 2 - 2 * a (i + 2) - 2 * a (i + 3)) +
      2 * (s + r / 2 - a i / 2 - a (i + 1) - a (i + 3)) * a (i + 1) +
      2 * (s + r / 2 - a i / 2 - a (i + 4) - a (i + 2)) * a (i + 4) +
      a i * a (i + 1) + a i * a (i + 4) := by
    intro i
    rw [Wpair_ff1 a r s hs i, Wpair_ff4 a r s hs i, Wpair_symm a r s true (i + 1) false i,
      Wpair_symm a r s true (i + 4) false i, Wpair_f1 a r s hs i, Wpair_f4 a r s hs i,
      (Wpair_tt a r s i).1, (Wpair_tt a r s i).2.1]
    field_simp; ring
  simp_rw [hrew]
  have hr : r = a 0 + a 1 + a 2 + a 3 + a 4 := by
    rw [← hsum, Fin.sum_univ_five]
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hr]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h02 : (0 : Fin 5) + 2 = 2 := by decide
  have h03 : (0 : Fin 5) + 3 = 3 := by decide
  have h04 : (0 : Fin 5) + 4 = 4 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h12 : (1 : Fin 5) + 2 = 3 := by decide
  have h13 : (1 : Fin 5) + 3 = 4 := by decide
  have h14 : (1 : Fin 5) + 4 = 0 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h22 : (2 : Fin 5) + 2 = 4 := by decide
  have h23 : (2 : Fin 5) + 3 = 0 := by decide
  have h24 : (2 : Fin 5) + 4 = 1 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h32 : (3 : Fin 5) + 2 = 0 := by decide
  have h33 : (3 : Fin 5) + 3 = 1 := by decide
  have h34 : (3 : Fin 5) + 4 = 2 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  have h42 : (4 : Fin 5) + 2 = 1 := by decide
  have h43 : (4 : Fin 5) + 3 = 2 := by decide
  have h44 : (4 : Fin 5) + 4 = 3 := by decide
  simp only [h01, h02, h03, h04, h11, h12, h13, h14, h21, h22, h23, h24,
    h31, h32, h33, h34, h41, h42, h43, h44]
  ring

private lemma adj_fin5_iff (x y : Fin 5) :
    (((x.val + 1) % 5 == y.val || (y.val + 1) % 5 == x.val) = true) ↔
      (y = x + 1 ∨ y = x + 4) := by
  fin_cases x <;> fin_cases y <;> decide


private lemma tf_incidence_cross {V : Type*} (G : SimpleGraph V) (htri : G.CliqueFree 3)
    (u : V) (U W : Finset V) :
    (∑ p ∈ U, ∑ q ∈ W, if G.Adj p q then (1 : ℚ) else 0) ≤
      ((U.filter (fun p => ¬ G.Adj u p)).card : ℚ) * (W.card : ℚ) +
      (U.card : ℚ) * ((W.filter (fun q => ¬ G.Adj u q)).card : ℚ) := by
  have hpt : ∀ p ∈ U, ∀ q ∈ W, (if G.Adj p q then (1 : ℚ) else 0) ≤
      (if ¬ G.Adj u p then (1 : ℚ) else 0) + (if ¬ G.Adj u q then (1 : ℚ) else 0) := by
    intro p _ q _
    by_cases hpq : G.Adj p q
    · by_cases hup : G.Adj u p
      · have huq : ¬ G.Adj u q := fun h => not_triangle htri hup h hpq
        simp [hpq, hup, huq]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  calc
    (∑ p ∈ U, ∑ q ∈ W, if G.Adj p q then (1 : ℚ) else 0)
      ≤ ∑ p ∈ U, ∑ q ∈ W, ((if ¬ G.Adj u p then (1 : ℚ) else 0) +
          (if ¬ G.Adj u q then (1 : ℚ) else 0)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpt p hp q hq
    _ = (∑ p ∈ U, ∑ _q ∈ W, if ¬ G.Adj u p then (1 : ℚ) else 0) +
        (∑ _p ∈ U, ∑ q ∈ W, if ¬ G.Adj u q then (1 : ℚ) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ((U.filter (fun p => ¬ G.Adj u p)).card : ℚ) * (W.card : ℚ) +
        (U.card : ℚ) * ((W.filter (fun q => ¬ G.Adj u q)).card : ℚ) := by
        have h1 : ∑ p ∈ U, (if ¬ G.Adj u p then (1 : ℚ) else 0) =
            ((U.filter (fun p => ¬ G.Adj u p)).card : ℚ) := by
          rw [Finset.card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have h2 : ∑ q ∈ W, (if ¬ G.Adj u q then (1 : ℚ) else 0) =
            ((W.filter (fun q => ¬ G.Adj u q)).card : ℚ) := by
          rw [Finset.card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, h1, h2]
        ring

end Erdos128R20H2Proof

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R20.H2 := by
  intro hH1 V _ G htri ⟨C, O, s, h54, hcore, hadj⟩
  let N := Fintype.card V
  by_cases hs0 : s = 0
  · subst hs0
    have hO0 : O.card = 0 := by omega
    have hN0 : N = 0 := by
      have hV0 : ∀ v : V, False := by
        intro v
        by_cases hv : v ∈ O
        · exact absurd (Finset.card_pos.mpr ⟨v, hv⟩) (by omega)
        · have hm : v ∈ (Finset.univ : Finset V).filter (fun w => w ∉ O ∧ C w = C v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩
          have hpos := Finset.card_pos.mpr ⟨v, hm⟩
          have := hcore (C v)
          omega
      exact Fintype.card_eq_zero_iff.mpr ⟨hV0⟩
    refine ⟨∅, ?_, ?_⟩
    · simp only [Set.ncard_empty, mul_zero, zero_add]; change 1 ≥ N; omega
    · have hE0 : (G.induce (∅ : Set V)).edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ u v => exact u.2
      rw [hE0, Set.ncard_empty]; simp
  · have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
    have hs_ne : (s : ℚ) ≠ 0 := ne_of_gt hs_pos
    let cls : Bool → Fin 5 → Finset V := fun b i =>
      if b then Finset.univ.filter (fun v => v ∈ O ∧ C v = i)
      else Finset.univ.filter (fun v => v ∉ O ∧ C v = i)
    have hmem_cls : ∀ b i v, v ∈ cls b i ↔ decide (v ∈ O) = b ∧ C v = i := by
      intro b i v
      cases b <;> simp [cls]
    let a : Fin 5 → ℚ := fun i => ((cls true i).card : ℚ)
    let r : ℚ := (O.card : ℚ)
    have hclsK : ∀ i : Fin 5, ((cls false i).card : ℚ) = (s : ℚ) := fun i => by
      simp only [cls, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast hcore i
    have hsum_a : ∑ i : Fin 5, a i = r := by
      have hpart : O.card = ∑ i : Fin 5, (cls true i).card := by
        have hbi : O = Finset.univ.biUnion (fun i : Fin 5 => cls true i) := by
          ext v
          simp only [hmem_cls, Finset.mem_biUnion, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨fun hv => ⟨C v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        rw [hbi, Finset.card_biUnion]
        intro i _ j _ hij
        change Disjoint (cls true i) (cls true j)
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rw [hmem_cls] at hvi hvj
        exact hij (hvi.2.symm.trans hvj.2)
      dsimp only [a, r]
      exact_mod_cast hpart.symm
    have hN_eq : (N : ℚ) = 5 * (s : ℚ) + r := by
      have hNnat : N = 5 * s + O.card := by
        have hsplit : (Finset.univ.filter (fun v : V => v ∈ O)).card +
            (Finset.univ.filter (fun v : V => v ∉ O)).card = (Finset.univ : Finset V).card :=
          Finset.card_filter_add_card_filter_not (fun v : V => v ∈ O)
        have hOcard : (Finset.univ.filter (fun v => v ∈ O)).card = O.card := by
          congr 1; ext v; simp
        have hKcard : (Finset.univ.filter (fun v => v ∉ O)).card = 5 * s := by
          have hbi : Finset.univ.filter (fun v => v ∉ O) =
              Finset.univ.biUnion (fun i : Fin 5 => cls false i) := by
            ext v
            simp only [hmem_cls, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
              decide_eq_false_iff_not]
            exact ⟨fun hv => ⟨C v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
          rw [hbi, Finset.card_biUnion]
          · simp only [cls, Bool.false_eq_true, ↓reduceIte, hcore, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
          · intro i _ j _ hij
            change Disjoint (cls false i) (cls false j)
            rw [Finset.disjoint_left]
            intro v hvi hvj
            rw [hmem_cls] at hvi hvj
            exact hij (hvi.2.symm.trans hvj.2)
        have : N = (Finset.univ : Finset V).card := rfl
        omega
      dsimp only [r]
      exact_mod_cast hNnat
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i => Nat.cast_nonneg _
    have hr_nonneg : 0 ≤ r := Nat.cast_nonneg _
    have h54q : 5 * r ≤ 4 * (s : ℚ) := by dsimp only [r]; exact_mod_cast h54
    let wTrial : Fin 5 → Bool → V → ℚ := fun k sgn v =>
      Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn (decide (v ∈ O)) (C v)
    have hw_bounds : ∀ k sgn v, 0 ≤ wTrial k sgn v ∧ wTrial k sgn v ≤ 1 := fun k sgn v =>
      Erdos128R20H2Proof.wVal_bounds a r (s : ℚ) hs_pos hsum_a ha_nonneg h54q k sgn (decide (v ∈ O)) (C v)
    have hsum_part : ∀ (f : V → ℚ),
        ∑ v : V, f v = ∑ b : Bool, ∑ c : Fin 5, ∑ v ∈ cls b c, f v := by
      intro f
      have hbi : (Finset.univ : Finset V) =
          (Finset.univ : Finset (Bool × Fin 5)).biUnion (fun p => cls p.1 p.2) := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, hmem_cls]
        exact ⟨(decide (v ∈ O), C v), rfl, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Bool × Fin 5)))
          (fun p : Bool × Fin 5 => cls p.1 p.2) := by
        intro p _ q _ hpq
        change Disjoint (cls p.1 p.2) (cls q.1 q.2)
        rw [Finset.disjoint_left]
        intro v hvp hvq
        rw [hmem_cls] at hvp hvq
        exact hpq (Prod.ext (hvp.1.symm.trans hvq.1) (hvp.2.symm.trans hvq.2))
      calc
        ∑ v : V, f v = ∑ p : Bool × Fin 5, ∑ v ∈ cls p.1 p.2, f v := by
          conv_lhs => rw [hbi]
          exact Finset.sum_biUnion hdisj
        _ = ∑ b : Bool, ∑ c : Fin 5, ∑ v ∈ cls b c, f v := Fintype.sum_prod_type _
    have hw_sum : ∀ k sgn, ∑ v : V, wTrial k sgn v = (N : ℚ) / 2 := by
      intro k sgn
      rw [hsum_part, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
      have h1 : ∀ c : Fin 5,
          (∑ v ∈ cls false c, wTrial k sgn v) + (∑ v ∈ cls true c, wTrial k sgn v) =
            (s : ℚ) * Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn false c +
            a c * Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn true c := by
        intro c
        have hK : ∑ v ∈ cls false c, wTrial k sgn v =
            (s : ℚ) * Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn false c := by
          have hcongr : ∑ v ∈ cls false c, wTrial k sgn v =
              ∑ _v ∈ cls false c, Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn false c := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨hb, hc⟩ := (hmem_cls false c v).mp hv
            simp only [wTrial, hb, hc]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, hclsK]
        have hA : ∑ v ∈ cls true c, wTrial k sgn v =
            a c * Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn true c := by
          have hcongr : ∑ v ∈ cls true c, wTrial k sgn v =
              ∑ _v ∈ cls true c, Erdos128R20H2Proof.wVal a r (s : ℚ) k sgn true c := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨hb, hc⟩ := (hmem_cls true c v).mp hv
            simp only [wTrial, hb, hc]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hK, hA]
      simp_rw [h1]
      rw [Erdos128R20H2Proof.sum_wVal_eq_half a r (s : ℚ) hs_ne k sgn, hN_eq]
    let eAdj : Bool → Fin 5 → Bool → Fin 5 → ℚ := fun b1 c1 b2 c2 =>
      ∑ u ∈ cls b1 c1, ∑ v ∈ cls b2 c2, if G.Adj u v then (1 : ℚ) else 0
    have heAdj_nonneg : ∀ b1 c1 b2 c2, 0 ≤ eAdj b1 c1 b2 c2 := fun _ _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have heAdj_le_mul : ∀ b1 c1 b2 c2, eAdj b1 c1 b2 c2 ≤ ((cls b1 c1).card : ℚ) * ((cls b2 c2).card : ℚ) := by
      intro b1 c1 b2 c2
      calc
        eAdj b1 c1 b2 c2 ≤ ∑ _u ∈ cls b1 c1, ∑ _v ∈ cls b2 c2, (1 : ℚ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = ((cls b1 c1).card : ℚ) * ((cls b2 c2).card : ℚ) := by simp
    have heAdj_symm : ∀ b1 c1 b2 c2, eAdj b1 c1 b2 c2 = eAdj b2 c2 b1 c1 := by
      intro b1 c1 b2 c2
      simp only [eAdj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by simp only [G.adj_comm]
    have heAdj_zero_of_illegal : ∀ b1 c1 b2 c2, (b1 = false ∨ b2 = false) →
        c2 ≠ c1 + 1 → c2 ≠ c1 + 4 → eAdj b1 c1 b2 c2 = 0 := by
      intro b1 c1 b2 c2 hb hne1 hne4
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      split_ifs with huv
      · exfalso
        obtain ⟨hb1, hc1⟩ := (hmem_cls b1 c1 u).mp hu
        obtain ⟨hb2, hc2⟩ := (hmem_cls b2 c2 v).mp hv
        rcases hadj u v huv with hlegal | ⟨huO, hvO⟩
        · rw [Erdos128R20H2Proof.adj_fin5_iff, hc1, hc2] at hlegal
          rcases hlegal with rfl | rfl
          · exact hne1 rfl
          · exact hne4 rfl
        · rcases hb with rfl | rfl
          · exact absurd huO (decide_eq_false_iff_not.mp hb1)
          · exact absurd hvO (decide_eq_false_iff_not.mp hb2)
      · rfl
    have htotal_eq : (∑ k : Fin 5, (Erdos128R20H2Proof.quad G (wTrial k false) +
        Erdos128R20H2Proof.quad G (wTrial k true))) =
        ∑ b1 : Bool, ∑ c1 : Fin 5, ∑ b2 : Bool, ∑ c2 : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) b1 c1 b2 c2 * eAdj b1 c1 b2 c2 := by
      have hswap : (∑ k : Fin 5, (Erdos128R20H2Proof.quad G (wTrial k false) +
          Erdos128R20H2Proof.quad G (wTrial k true))) =
          ∑ u : V, ∑ v : V, if G.Adj u v then
            Erdos128R20H2Proof.Wpair a r (s : ℚ) (decide (u ∈ O)) (C u) (decide (v ∈ O)) (C v)
          else 0 := by
        simp only [Erdos128R20H2Proof.quad, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : G.Adj u v
        · simp only [huv, ↓reduceIte, Erdos128R20H2Proof.Wpair, wTrial]
        · simp [huv]
      rw [hswap, hsum_part]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ => ?_
      have hinner : ∀ u ∈ cls b1 c1,
          (∑ v : V, if G.Adj u v then
            Erdos128R20H2Proof.Wpair a r (s : ℚ) (decide (u ∈ O)) (C u) (decide (v ∈ O)) (C v)
          else 0) =
          ∑ b2 : Bool, ∑ c2 : Fin 5,
            Erdos128R20H2Proof.Wpair a r (s : ℚ) b1 c1 b2 c2 *
              ∑ v ∈ cls b2 c2, if G.Adj u v then (1 : ℚ) else 0 := by
        intro u hu
        rw [hsum_part]
        obtain ⟨hub, huc⟩ := (hmem_cls b1 c1 u).mp hu
        refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨hvb, hvc⟩ := (hmem_cls b2 c2 v).mp hv
        split_ifs
        · rw [hub, huc, hvb, hvc, mul_one]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      simp only [eAdj, ← Finset.mul_sum]
    -- Define x, e, f, m, n for R20.H1
    let Wset : Fin 5 → Finset V := fun i => cls true (i + 4) ∪ cls true (i + 1)
    have hWdisj : ∀ i : Fin 5, Disjoint (cls true (i + 4)) (cls true (i + 1)) := by
      intro i
      rw [Finset.disjoint_left]
      intro v h4 h1
      rw [hmem_cls] at h4 h1
      have : (i + 4 : Fin 5) = i + 1 := h4.2.symm.trans h1.2
      exact absurd (add_left_cancel this) (by decide)
    have hWcard : ∀ i : Fin 5, ((Wset i).card : ℚ) = a (i + 4) + a (i + 1) := by
      intro i
      simp only [Wset, Finset.card_union_of_disjoint (hWdisj i), Nat.cast_add, a]
    let missEdge : Fin 5 → Fin 5 → ℚ := fun i j =>
      ∑ u ∈ cls false i, (((cls true j).filter (fun p => ¬ G.Adj u p)).card : ℚ)
    let xv : Fin 5 → ℚ := fun i => eAdj true (i + 4) true (i + 1)
    let ev : Fin 5 → ℚ := fun i => eAdj true (i + 4) true (i + 4) / 2
    let fv : Fin 5 → ℚ := fun i => eAdj true (i + 1) true (i + 1) / 2
    let mv : Fin 5 → ℚ := fun i => missEdge i (i + 4) / (s : ℚ)
    let nv : Fin 5 → ℚ := fun i => missEdge i (i + 1) / (s : ℚ)
    have heAdj_KA : ∀ i j : Fin 5, eAdj false i true j = (s : ℚ) * a j - missEdge i j := by
      intro i j
      simp only [eAdj, missEdge]
      have h1 : ∀ u ∈ cls false i,
          (∑ v ∈ cls true j, if G.Adj u v then (1 : ℚ) else 0) +
          (((cls true j).filter (fun p => ¬ G.Adj u p)).card : ℚ) = a j := by
        intro u _
        have hnat : ((cls true j).filter (G.Adj u)).card +
            ((cls true j).filter (fun p => ¬ G.Adj u p)).card = (cls true j).card :=
          Finset.card_filter_add_card_filter_not (G.Adj u)
        have hq : (((cls true j).filter (G.Adj u)).card : ℚ) +
            (((cls true j).filter (fun p => ¬ G.Adj u p)).card : ℚ) = a j := by
          dsimp only [a]; exact_mod_cast hnat
        have hfilt : (∑ v ∈ cls true j, if G.Adj u v then (1 : ℚ) else 0) =
            (((cls true j).filter (G.Adj u)).card : ℚ) := by
          rw [Finset.card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        linarith
      have hsum_eq : (∑ u ∈ cls false i, ∑ v ∈ cls true j, if G.Adj u v then (1 : ℚ) else 0) +
          (∑ u ∈ cls false i, (((cls true j).filter (fun p => ¬ G.Adj u p)).card : ℚ)) =
          ∑ _u ∈ cls false i, a j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl h1
      rw [Finset.sum_const, nsmul_eq_mul, hclsK i] at hsum_eq
      linarith
    have hW_edges : ∀ i : Fin 5,
        (∑ p ∈ Wset i, ∑ q ∈ Wset i, if G.Adj p q then (1 : ℚ) else 0) =
          2 * (xv i + ev i + fv i) := by
      intro i
      have hdisj := hWdisj i
      have h1 : (∑ p ∈ cls true (i + 4) ∪ cls true (i + 1),
          ∑ q ∈ cls true (i + 4) ∪ cls true (i + 1), if G.Adj p q then (1 : ℚ) else 0) =
          eAdj true (i + 4) true (i + 4) + eAdj true (i + 4) true (i + 1) +
          eAdj true (i + 1) true (i + 4) + eAdj true (i + 1) true (i + 1) := by
        rw [Finset.sum_union hdisj]
        simp only [Finset.sum_union hdisj, Finset.sum_add_distrib, eAdj]
        ring
      have hsym := heAdj_symm true (i + 1) true (i + 4)
      dsimp only [Wset, xv, ev, fv]
      linarith
    have hcond : ∀ i : Fin 5,
        let A := a (i + 4); let B := a (i + 1);
        0 ≤ xv i ∧ 0 ≤ ev i ∧ 0 ≤ fv i ∧ 0 ≤ mv i ∧ 0 ≤ nv i ∧
        xv i ≤ A * B ∧ ev i ≤ A ^ 2 / 4 ∧ fv i ≤ B ^ 2 / 4 ∧ mv i ≤ A ∧ nv i ≤ B ∧
        xv i ≤ B * mv i + A * nv i ∧ ev i ≤ A * mv i ∧ fv i ≤ B * nv i ∧
        xv i + ev i + fv i ≤ (A + B) * (mv i + nv i) ∧ xv i + ev i + fv i ≤ (A + B) ^ 2 / 4 := by
      intro i
      dsimp only
      have hmiss_le : ∀ j : Fin 5, missEdge i j ≤ (s : ℚ) * a j := by
        intro j
        calc
          missEdge i j ≤ ∑ _u ∈ cls false i, a j := by
            refine Finset.sum_le_sum fun u _ => ?_
            dsimp only [a]
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = (s : ℚ) * a j := by rw [Finset.sum_const, nsmul_eq_mul, hclsK i]
      refine ⟨heAdj_nonneg _ _ _ _,
        div_nonneg (heAdj_nonneg _ _ _ _) (by norm_num),
        div_nonneg (heAdj_nonneg _ _ _ _) (by norm_num),
        div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hs_pos.le,
        div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hs_pos.le,
        heAdj_le_mul true (i + 4) true (i + 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hm := Erdos128R20H2Proof.mantel_ordered G htri (cls true (i + 4))
        dsimp only [ev, eAdj, a] at hm ⊢; linarith
      · have hm := Erdos128R20H2Proof.mantel_ordered G htri (cls true (i + 1))
        dsimp only [fv, eAdj, a] at hm ⊢; linarith
      · dsimp only [mv]; rw [div_le_iff₀ hs_pos]; linarith [hmiss_le (i + 4)]
      · dsimp only [nv]; rw [div_le_iff₀ hs_pos]; linarith [hmiss_le (i + 1)]
      · have hsum_x : ∑ _u ∈ cls false i, xv i ≤
            ∑ u ∈ cls false i, ((((cls true (i + 4)).filter (fun p => ¬ G.Adj u p)).card : ℚ) * a (i + 1) +
              a (i + 4) * (((cls true (i + 1)).filter (fun q => ¬ G.Adj u q)).card : ℚ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          simpa only [xv, eAdj, a] using
            Erdos128R20H2Proof.tf_incidence_cross G htri u (cls true (i + 4)) (cls true (i + 1))
        rw [Finset.sum_const, nsmul_eq_mul, hclsK i, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum] at hsum_x
        have hmul : (s : ℚ) * xv i ≤ (s : ℚ) * (a (i + 1) * mv i + a (i + 4) * nv i) := by
          have hrew : (s : ℚ) * (a (i + 1) * mv i + a (i + 4) * nv i) =
              missEdge i (i + 4) * a (i + 1) + a (i + 4) * missEdge i (i + 1) := by
            dsimp only [mv, nv]; field_simp
          linarith
        exact le_of_mul_le_mul_left hmul hs_pos
      · have hsum_e : ∑ _u ∈ cls false i, (2 * ev i) ≤
            ∑ u ∈ cls false i, (2 * a (i + 4) *
              (((cls true (i + 4)).filter (fun p => ¬ G.Adj u p)).card : ℚ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have htf := Erdos128R20H2Proof.tf_incidence_ordered G htri u (cls true (i + 4))
          dsimp only [ev, eAdj, a] at htf ⊢; linarith
        rw [Finset.sum_const, nsmul_eq_mul, hclsK i, ← Finset.mul_sum] at hsum_e
        have hmul : (s : ℚ) * (2 * ev i) ≤ (s : ℚ) * (2 * (a (i + 4) * mv i)) := by
          have hrew : (s : ℚ) * (2 * (a (i + 4) * mv i)) = 2 * a (i + 4) * missEdge i (i + 4) := by
            dsimp only [mv]; field_simp
          linarith
        nlinarith [le_of_mul_le_mul_left hmul hs_pos]
      · have hsum_f : ∑ _u ∈ cls false i, (2 * fv i) ≤
            ∑ u ∈ cls false i, (2 * a (i + 1) *
              (((cls true (i + 1)).filter (fun p => ¬ G.Adj u p)).card : ℚ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have htf := Erdos128R20H2Proof.tf_incidence_ordered G htri u (cls true (i + 1))
          dsimp only [fv, eAdj, a] at htf ⊢; linarith
        rw [Finset.sum_const, nsmul_eq_mul, hclsK i, ← Finset.mul_sum] at hsum_f
        have hmul : (s : ℚ) * (2 * fv i) ≤ (s : ℚ) * (2 * (a (i + 1) * nv i)) := by
          have hrew : (s : ℚ) * (2 * (a (i + 1) * nv i)) = 2 * a (i + 1) * missEdge i (i + 1) := by
            dsimp only [nv]; field_simp
          linarith
        nlinarith [le_of_mul_le_mul_left hmul hs_pos]
      · have hmiss_W : ∑ u ∈ cls false i, (((Wset i).filter (fun p => ¬ G.Adj u p)).card : ℚ) =
            missEdge i (i + 4) + missEdge i (i + 1) := by
          simp only [missEdge, Wset, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.filter_union, Finset.card_union_of_disjoint]
          · exact Nat.cast_add _ _
          · exact (hWdisj i).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsum_W : ∑ _u ∈ cls false i, (2 * (xv i + ev i + fv i)) ≤
            ∑ u ∈ cls false i, (2 * (a (i + 4) + a (i + 1)) *
              (((Wset i).filter (fun p => ¬ G.Adj u p)).card : ℚ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have htf := Erdos128R20H2Proof.tf_incidence_ordered G htri u (Wset i)
          rw [hWcard i, hW_edges i] at htf
          exact htf
        rw [Finset.sum_const, nsmul_eq_mul, hclsK i, ← Finset.mul_sum, hmiss_W] at hsum_W
        have hmul : (s : ℚ) * (2 * (xv i + ev i + fv i)) ≤
            (s : ℚ) * (2 * ((a (i + 4) + a (i + 1)) * (mv i + nv i))) := by
          have hrew : (s : ℚ) * (2 * ((a (i + 4) + a (i + 1)) * (mv i + nv i))) =
              2 * (a (i + 4) + a (i + 1)) * (missEdge i (i + 4) + missEdge i (i + 1)) := by
            dsimp only [mv, nv]; field_simp
          linarith
        nlinarith [le_of_mul_le_mul_left hmul hs_pos]
      · have hm := Erdos128R20H2Proof.mantel_ordered G htri (Wset i)
        rw [hWcard i, hW_edges i] at hm
        linarith
    have htotal_bound : (∑ k : Fin 5, (Erdos128R20H2Proof.quad G (wTrial k false) +
        Erdos128R20H2Proof.quad G (wTrial k true))) ≤ 10 * (2 * (N : ℚ) ^ 2 / 50) := by
      rw [htotal_eq]
      have hblk_ff : (∑ c1 : Fin 5, ∑ c2 : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false c1 false c2 * eAdj false c1 false c2) ≤
          ∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 1) * ((s : ℚ) * (s : ℚ)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 4) * ((s : ℚ) * (s : ℚ))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hrot := Equiv.sum_comp (Equiv.addLeft i)
          (fun c2 => Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false c2 * eAdj false i false c2)
        rw [← hrot, Fin.sum_univ_five]
        have hz0 : eAdj false i false (i + 0) = 0 := heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
          (by intro h; exact absurd (add_left_cancel h) (by decide))
          (by intro h; exact absurd (add_left_cancel h) (by decide))
        have hz2 : eAdj false i false (i + 2) = 0 := heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
          (by intro h; exact absurd (add_left_cancel h) (by decide))
          (by intro h; exact absurd (add_left_cancel h) (by decide))
        have hz3 : eAdj false i false (i + 3) = 0 := heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
          (by intro h; exact absurd (add_left_cancel h) (by decide))
          (by intro h; exact absurd (add_left_cancel h) (by decide))
        change Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 0) * eAdj false i false (i + 0) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 1) * eAdj false i false (i + 1) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 2) * eAdj false i false (i + 2) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 3) * eAdj false i false (i + 3) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 4) * eAdj false i false (i + 4) ≤ _
        rw [hz0, hz2, hz3]
        have hle1 : eAdj false i false (i + 1) ≤ (s : ℚ) * (s : ℚ) := by
          simpa [hclsK] using heAdj_le_mul false i false (i + 1)
        have hle4 : eAdj false i false (i + 4) ≤ (s : ℚ) * (s : ℚ) := by
          simpa [hclsK] using heAdj_le_mul false i false (i + 4)
        have hw1 := Erdos128R20H2Proof.Wpair_nonneg a r (s : ℚ) hs_pos hsum_a ha_nonneg h54q false i false (i + 1)
        have hw4 := Erdos128R20H2Proof.Wpair_nonneg a r (s : ℚ) hs_pos hsum_a ha_nonneg h54q false i false (i + 4)
        nlinarith
      have hblk_ft : (∑ c1 : Fin 5, ∑ c2 : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false c1 true c2 * eAdj false c1 true c2) =
          ∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 1) * ((s : ℚ) * a (i + 1) - missEdge i (i + 1)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 4) * ((s : ℚ) * a (i + 4) - missEdge i (i + 4))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrot := Equiv.sum_comp (Equiv.addLeft i)
          (fun c2 => Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true c2 * eAdj false i true c2)
        rw [← hrot, Fin.sum_univ_five]
        have hz0 : eAdj false i true (i + 0) = 0 := heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
          (by intro h; exact absurd (add_left_cancel h) (by decide))
          (by intro h; exact absurd (add_left_cancel h) (by decide))
        have hz2 : eAdj false i true (i + 2) = 0 := heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
          (by intro h; exact absurd (add_left_cancel h) (by decide))
          (by intro h; exact absurd (add_left_cancel h) (by decide))
        have hz3 : eAdj false i true (i + 3) = 0 := heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
          (by intro h; exact absurd (add_left_cancel h) (by decide))
          (by intro h; exact absurd (add_left_cancel h) (by decide))
        change Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 0) * eAdj false i true (i + 0) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 1) * eAdj false i true (i + 1) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 2) * eAdj false i true (i + 2) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 3) * eAdj false i true (i + 3) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 4) * eAdj false i true (i + 4) = _
        rw [hz0, hz2, hz3, heAdj_KA, heAdj_KA]
        ring
      have hblk_tf : (∑ c1 : Fin 5, ∑ c2 : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true c1 false c2 * eAdj true c1 false c2) =
          ∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 1) false i * (a (i + 1) * (s : ℚ) - missEdge i (i + 1)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 4) false i * (a (i + 4) * (s : ℚ) - missEdge i (i + 4))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrot := Equiv.sum_comp (Equiv.addLeft i)
          (fun c1 => Erdos128R20H2Proof.Wpair a r (s : ℚ) true c1 false i * eAdj true c1 false i)
        rw [← hrot, Fin.sum_univ_five]
        have hz0 : eAdj true (i + 0) false i = 0 := by
          rw [heAdj_symm]
          exact heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
            (by intro h; exact absurd (add_left_cancel h) (by decide))
            (by intro h; exact absurd (add_left_cancel h) (by decide))
        have hz2 : eAdj true (i + 2) false i = 0 := by
          rw [heAdj_symm]
          exact heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
            (by intro h; exact absurd (add_left_cancel h) (by decide))
            (by intro h; exact absurd (add_left_cancel h) (by decide))
        have hz3 : eAdj true (i + 3) false i = 0 := by
          rw [heAdj_symm]
          exact heAdj_zero_of_illegal _ _ _ _ (Or.inl rfl)
            (by intro h; exact absurd (add_left_cancel h) (by decide))
            (by intro h; exact absurd (add_left_cancel h) (by decide))
        change Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 0) false i * eAdj true (i + 0) false i +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 1) false i * eAdj true (i + 1) false i +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 2) false i * eAdj true (i + 2) false i +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 3) false i * eAdj true (i + 3) false i +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 4) false i * eAdj true (i + 4) false i = _
        rw [hz0, hz2, hz3, heAdj_symm true (i + 1) false i, heAdj_symm true (i + 4) false i,
          heAdj_KA, heAdj_KA]
        ring
      have hblk_tt : (∑ c1 : Fin 5, ∑ c2 : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true c1 true c2 * eAdj true c1 true c2) ≤
          (∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 1) * (a i * a (i + 1)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 4) * (a i * a (i + 4)))) +
          ∑ i : Fin 5, (6 * xv i + (9 / 2 : ℚ) * ev i + (9 / 2 : ℚ) * fv i) := by
        have hsplit : (∑ c1 : Fin 5, ∑ c2 : Fin 5,
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true c1 true c2 * eAdj true c1 true c2) =
            (∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 1) * eAdj true i true (i + 1) +
              Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 4) * eAdj true i true (i + 4))) +
            (∑ i : Fin 5, ((9 / 2 : ℚ) * eAdj true i true i +
              3 * eAdj true i true (i + 2) + 3 * eAdj true i true (i + 3))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrot := Equiv.sum_comp (Equiv.addLeft i)
            (fun c2 => Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true c2 * eAdj true i true c2)
          rw [← hrot, Fin.sum_univ_five]
          change Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 0) * eAdj true i true (i + 0) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 1) * eAdj true i true (i + 1) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 2) * eAdj true i true (i + 2) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 3) * eAdj true i true (i + 3) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 4) * eAdj true i true (i + 4) = _
          obtain ⟨_, _, htt2, htt3, htt0⟩ := Erdos128R20H2Proof.Wpair_tt a r (s : ℚ) i
          rw [htt0, htt2, htt3, add_zero]
          ring
        rw [hsplit]
        refine add_le_add ?_ (le_of_eq ?_)
        · refine Finset.sum_le_sum fun i _ => ?_
          have hle1 : eAdj true i true (i + 1) ≤ a i * a (i + 1) := heAdj_le_mul true i true (i + 1)
          have hle4 : eAdj true i true (i + 4) ≤ a i * a (i + 4) := heAdj_le_mul true i true (i + 4)
          obtain ⟨htt1, htt4, _, _, _⟩ := Erdos128R20H2Proof.Wpair_tt a r (s : ℚ) i
          rw [htt1, htt4]
          linarith
        · have hrot1 : ∑ i : Fin 5, eAdj true (i + 1) true (i + 1) = ∑ i : Fin 5, eAdj true i true i :=
            Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun i => eAdj true i true i)
          have hrot4 : ∑ i : Fin 5, eAdj true (i + 4) true (i + 4) = ∑ i : Fin 5, eAdj true i true i :=
            Equiv.sum_comp (Equiv.addRight (4 : Fin 5)) (fun i => eAdj true i true i)
          have hrot2 : ∑ i : Fin 5, eAdj true (i + 4) true (i + 1) = ∑ i : Fin 5, eAdj true i true (i + 2) := by
            have h := Equiv.sum_comp (Equiv.addRight (4 : Fin 5)) (fun i => eAdj true i true (i + 2))
            rw [← h]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : (i + 4 : Fin 5) + 2 = i + 1 := by fin_cases i <;> decide
            change eAdj true (i + 4) true (i + 1) = eAdj true (i + 4) true ((i + 4) + 2)
            rw [this]
          have hrot3 : ∑ i : Fin 5, eAdj true i true (i + 2) = ∑ i : Fin 5, eAdj true i true (i + 3) := by
            have h := Equiv.sum_comp (Equiv.addRight (2 : Fin 5)) (fun i => eAdj true i true (i + 3))
            rw [← h]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : (i + 2 : Fin 5) + 3 = i := by fin_cases i <;> decide
            change eAdj true i true (i + 2) = eAdj true (i + 2) true ((i + 2) + 3)
            rw [this, heAdj_symm]
          dsimp only [xv, ev, fv]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
          linarith
      have h4blk : (∑ b1 : Bool, ∑ c1 : Fin 5, ∑ b2 : Bool, ∑ c2 : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) b1 c1 b2 c2 * eAdj b1 c1 b2 c2) =
          (∑ c1 : Fin 5, ∑ c2 : Fin 5, Erdos128R20H2Proof.Wpair a r (s : ℚ) false c1 false c2 * eAdj false c1 false c2) +
          (∑ c1 : Fin 5, ∑ c2 : Fin 5, Erdos128R20H2Proof.Wpair a r (s : ℚ) false c1 true c2 * eAdj false c1 true c2) +
          (∑ c1 : Fin 5, ∑ c2 : Fin 5, Erdos128R20H2Proof.Wpair a r (s : ℚ) true c1 false c2 * eAdj true c1 false c2) +
          (∑ c1 : Fin 5, ∑ c2 : Fin 5, Erdos128R20H2Proof.Wpair a r (s : ℚ) true c1 true c2 * eAdj true c1 true c2) := by
        simp only [Fintype.sum_bool, Finset.sum_add_distrib]
        ring
      have hmiss_eq : ∀ i : Fin 5,
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 1) * missEdge i (i + 1) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 4) * missEdge i (i + 4) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 1) false i * missEdge i (i + 1) +
          Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 4) false i * missEdge i (i + 4) =
          2 * (((s : ℚ) + r / 2 - a i / 2 - a (i + 4) - a (i + 2)) * mv i +
               ((s : ℚ) + r / 2 - a i / 2 - a (i + 1) - a (i + 3)) * nv i) := by
        intro i
        rw [Erdos128R20H2Proof.Wpair_symm a r (s : ℚ) true (i + 1) false i,
          Erdos128R20H2Proof.Wpair_symm a r (s : ℚ) true (i + 4) false i,
          Erdos128R20H2Proof.Wpair_f1 a r (s : ℚ) hs_ne i,
          Erdos128R20H2Proof.Wpair_f4 a r (s : ℚ) hs_ne i]
        dsimp only [mv, nv]
        field_simp; ring
      have hH1_app := hH1 a r (s : ℚ) hs_pos hr_nonneg hsum_a ha_nonneg h54q xv ev fv mv nv hcond
      have hlaw := Erdos128R20H2Proof.lawful_sum_identity a r (s : ℚ) hs_ne hsum_a
      have hcomb_sum : (∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 1) * ((s : ℚ) * (s : ℚ)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 4) * ((s : ℚ) * (s : ℚ)))) +
          (∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 1) * ((s : ℚ) * a (i + 1) - missEdge i (i + 1)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 4) * ((s : ℚ) * a (i + 4) - missEdge i (i + 4)))) +
          (∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 1) false i * (a (i + 1) * (s : ℚ) - missEdge i (i + 1)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 4) false i * (a (i + 4) * (s : ℚ) - missEdge i (i + 4)))) +
          (∑ i : Fin 5, (Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 1) * (a i * a (i + 1)) +
            Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 4) * (a i * a (i + 4)))) +
          (∑ i : Fin 5, (6 * xv i + (9 / 2 : ℚ) * ev i + (9 / 2 : ℚ) * fv i)) =
          (∑ i : Fin 5,
            (Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 1) * ((s : ℚ) * (s : ℚ)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) false i false (i + 4) * ((s : ℚ) * (s : ℚ)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 1) * ((s : ℚ) * a (i + 1)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) false i true (i + 4) * ((s : ℚ) * a (i + 4)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 1) false i * (a (i + 1) * (s : ℚ)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) true (i + 4) false i * (a (i + 4) * (s : ℚ)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 1) * (a i * a (i + 1)) +
             Erdos128R20H2Proof.Wpair a r (s : ℚ) true i true (i + 4) * (a i * a (i + 4)))) +
          2 * ∑ i : Fin 5, (3 * xv i + 9 * ev i / 4 + 9 * fv i / 4
            - ((s : ℚ) + r / 2 - a i / 2 - a (i + 4) - a (i + 2)) * mv i
            - ((s : ℚ) + r / 2 - a i / 2 - a (i + 1) - a (i + 3)) * nv i) := by
        rw [Finset.mul_sum]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        linarith [hmiss_eq i]
      rw [h4blk]
      have hNsq : (5 * (s : ℚ) + r) ^ 2 = (N : ℚ) ^ 2 := by rw [hN_eq]
      linarith
    have hex_trial : ∃ (k : Fin 5) (sgn : Bool),
        Erdos128R20H2Proof.quad G (wTrial k sgn) ≤ 2 * (N : ℚ) ^ 2 / 50 := by
      by_contra hall
      push Not at hall
      have hsum_gt : 10 * (2 * (N : ℚ) ^ 2 / 50) <
          ∑ k : Fin 5, (Erdos128R20H2Proof.quad G (wTrial k false) +
            Erdos128R20H2Proof.quad G (wTrial k true)) := by
        have hlt : ∀ k : Fin 5, 2 * (2 * (N : ℚ) ^ 2 / 50) <
            Erdos128R20H2Proof.quad G (wTrial k false) + Erdos128R20H2Proof.quad G (wTrial k true) := fun k => by
          linarith [hall k false, hall k true]
        have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 5))
          (fun k _ => hlt k)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
        linarith
      linarith
    obtain ⟨k, sgn, hk_quad⟩ := hex_trial
    have hdiv_le : ((N / 2 : ℕ) : ℚ) ≤ ∑ v : V, wTrial k sgn v := by
      rw [hw_sum]
      have hnat : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      have hq : (2 : ℚ) * ((N / 2 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hnat
      linarith
    obtain ⟨S, hSc, hSq⟩ := Erdos128R20H2Proof.lossless_rounding G (wTrial k sgn)
      (hw_bounds k sgn) (N / 2) hdiv_le
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hSc]
      omega
    · have hq : (50 * (G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤ ((N : ℚ) ^ 2) := by linarith
      exact_mod_cast hq
