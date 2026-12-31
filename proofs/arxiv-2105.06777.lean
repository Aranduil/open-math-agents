import OMAStatements.S_arxiv_2105_06777
import Mathlib

namespace OMA.P_arxiv_2105_06777

open OMA.S_arxiv_2105_06777

/-- The path graph `P_4` on 4 vertices `0 - 1 - 2 - 3`. -/
def P4 : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

lemma P4_adj_01 : P4.Adj 0 1 := Or.inl rfl
lemma P4_adj_12 : P4.Adj 1 2 := Or.inl rfl
lemma P4_adj_23 : P4.Adj 2 3 := Or.inl rfl

lemma P4_reachable_zero : ∀ v : Fin 4, P4.Reachable v 0 := by
  intro v
  match v with
  | ⟨0, _⟩ => exact SimpleGraph.Reachable.refl 0
  | ⟨1, _⟩ => exact P4_adj_01.symm.reachable
  | ⟨2, _⟩ => exact P4_adj_12.symm.reachable.trans P4_adj_01.symm.reachable
  | ⟨3, _⟩ =>
    exact P4_adj_23.symm.reachable.trans
      (P4_adj_12.symm.reachable.trans P4_adj_01.symm.reachable)

lemma P4_connected : P4.Connected :=
  ⟨fun u v => (P4_reachable_zero u).trans (P4_reachable_zero v).symm⟩

instance : DecidableRel P4.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val+1=v.val ∨ v.val+1=u.val))

lemma P4_isTree : P4.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨P4_connected,?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide +kernel

section BlowupP4

variable (sizes : Fin 4 → ℕ) (isClique : Fin 4 → Bool)

abbrev BV (sizes : Fin 4 → ℕ) := (i : Fin 4) × Fin (sizes i)

/-- Every vertex in `B = blowup P4 sizes isClique` only connects to its own block or adjacent
blocks in `P4`. -/
lemma B_adj_step {u v : BV sizes} (h : (blowup P4 sizes isClique).Adj u v) :
    u.1.val = v.1.val ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  exact h.2.elim Or.inr fun z => Or.inl (congrArg Fin.val z.1)

lemma B_adj_of_P4 {u v : BV sizes} (h : P4.Adj u.1 v.1) :
    (blowup P4 sizes isClique).Adj u v := by
  refine ⟨fun heq => P4.loopless.irrefl u.1 (heq ▸ h), Or.inl h⟩

-- Every pair of blocks is adjacent, has a common neighbor, or consists of the two ends.
lemma short (hpos : ∀ i, 0 < sizes i) (u v : BV sizes) :
    (blowup P4 sizes isClique).Reachable u v ∧
    ((blowup P4 sizes isClique).dist u v ≤ 2 ∨
      (blowup P4 sizes isClique).dist u v ≤ 3 ∧
        ((u.1.val=0 ∧ v.1.val=3) ∨ (u.1.val=3 ∧ v.1.val=0))) := by
  have h : ∀ a b : Fin 4, P4.Adj a b ∨ (∃ i, P4.Adj a i ∧ P4.Adj i b) ∨
      ((a.val=0 ∧ b.val=3) ∨ (a.val=3 ∧ b.val=0)) ∧
        ∃ i j, P4.Adj a i ∧ P4.Adj i j ∧ P4.Adj j b := by decide
  let r (i : Fin 4) : BV sizes := ⟨i,0,hpos i⟩
  let B := blowup P4 sizes isClique
  rcases h u.1 v.1 with a | ⟨i,a,b⟩ | ⟨e,i,j,a,b,c⟩
  · have t : B.Adj u v := B_adj_of_P4 _ _ a
    exact ⟨t.reachable, Or.inl (le_trans (SimpleGraph.dist_eq_one_iff_adj.mpr t).le (by decide))⟩
  · have a' : B.Adj u (r i) := B_adj_of_P4 _ _ a
    have b' : B.Adj (r i) v := B_adj_of_P4 _ _ b
    exact ⟨a'.reachable.trans b'.reachable, Or.inl (SimpleGraph.dist_le (.cons a' (.cons b' .nil)))⟩
  · have a' : B.Adj u (r i) := B_adj_of_P4 _ _ a
    have b' : B.Adj (r i) (r j) := B_adj_of_P4 _ _ b
    have c' : B.Adj (r j) v := B_adj_of_P4 _ _ c
    exact ⟨a'.reachable.trans (b'.reachable.trans c'.reachable),
      Or.inr ⟨SimpleGraph.dist_le (.cons a' (.cons b' (.cons c' .nil))),e⟩⟩

lemma B_dist_eq_two_of_02 (hpos : ∀ i, 0 < sizes i) {u v : BV sizes} (hu : u.1 = 0) (hv : v.1 = 2) :
    (blowup P4 sizes isClique).dist u v = 2 := by
  obtain ⟨hr,hs⟩ := short sizes isClique hpos u v
  have hn : u ≠ v := by intro h; rw [h,hv] at hu; contradiction
  have hne := hr.dist_eq_zero_iff.not.mpr hn
  have h1 : (blowup P4 sizes isClique).dist u v ≠ 1 := by
    intro e
    have t := B_adj_step sizes isClique (SimpleGraph.dist_eq_one_iff_adj.mp e)
    simp [hu,hv] at t
  simp [hu,hv] at hs
  omega

lemma x3_only_on_22 (hpos : ∀ i, 0 < sizes i) {u v x3 : BV sizes} (hx3 : x3.1 = 3)
    {w : Fin ((blowup P4 sizes isClique).dist u v + 1) → BV sizes}
    (hw : w ∈ shortestPaths (blowup P4 sizes isClique) u v)
    (hpass : passesThrough x3 w) :
    u.1 = 2 ∧ v.1 = 2 ∧ isClique 2 = false ∧ (blowup P4 sizes isClique).dist u v = 2 := by
  let B := blowup P4 sizes isClique
  let L := B.dist u v
  have hmem : w 0 = u ∧ w ⟨L, Nat.lt_succ_self L⟩ = v ∧
      ∀ k : Fin L, B.Adj (w k.castSucc) (w k.succ) := by
    simpa [shortestPaths, B, L] using hw
  rcases hmem with ⟨hw0, hwL, hwadj⟩
  obtain ⟨k, hkpos, hklt, hwk⟩ := hpass
  change k.val < L at hklt
  have ds := (short sizes isClique hpos u v).2
  have hLle3 : L ≤ 3 := by unfold L B;omega
  have hLge2 : 2 ≤ L := by omega
  -- Case 1: L = 3 -> blocks must go 0 -> 1 -> 2 -> 3 or 3 -> 2 -> 1 -> 0, never hitting 3 internally!
  by_cases hL3 : L = 3
  · exfalso
    have h0L : 0 < L := by omega
    have h1L : 1 < L := by omega
    have h2L : 2 < L := by omega
    have hstep0 := B_adj_step sizes isClique (hwadj ⟨0, h0L⟩)
    have hstep1 := B_adj_step sizes isClique (hwadj ⟨1, h1L⟩)
    have hstep2 := B_adj_step sizes isClique (hwadj ⟨2, h2L⟩)
    have huv03 : (u.1.val = 0 ∧ v.1.val = 3) ∨ (u.1.val = 3 ∧ v.1.val = 0) := by
      exact (ds.resolve_left (show ¬ L ≤ 2 by omega)).2
    have h0_eq : (⟨0, h0L⟩ : Fin L).castSucc = 0 := rfl
    have h2_eq : (⟨2, h2L⟩ : Fin L).succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp [hL3])
    have h1_eq : (⟨0, h0L⟩ : Fin L).succ = (⟨1, h1L⟩ : Fin L).castSucc := rfl
    have h2'_eq : (⟨1, h1L⟩ : Fin L).succ = (⟨2, h2L⟩ : Fin L).castSucc := rfl
    rw [h0_eq, hw0] at hstep0
    rw [← h1_eq] at hstep1
    rw [← h2'_eq, h2_eq, hwL] at hstep2
    have hkv : (w k).1.val = 3 := by rw [hwk, hx3]; rfl
    have hk12 : k = (⟨0, h0L⟩ : Fin L).succ ∨ k = (⟨1, h1L⟩ : Fin L).succ := by
      have : k.val = 1 ∨ k.val = 2 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext (by simp [h]))
      · exact Or.inr (Fin.ext (by simp [h]))
    rcases hk12 with rfl | rfl <;> omega
  -- Case 2: L = 2 -> k = 1, so u ~ x3 ~ v and ¬ B.Adj u v!
  · have hL2 : L = 2 := by omega
    have hk1 : k.val = 1 := by omega
    have hu_x3 : B.Adj u x3 := by
      have h := hwadj ⟨0, by omega⟩
      have h0 : (⟨0, by omega⟩ : Fin L).castSucc = 0 := rfl
      have h1 : (⟨0, by omega⟩ : Fin L).succ = k := Fin.ext (by simp [hk1])
      rw [h0, h1, hw0, hwk] at h
      exact h
    have hx3_v : B.Adj x3 v := by
      have h := hwadj ⟨1, by omega⟩
      have h1 : (⟨1, by omega⟩ : Fin L).castSucc = k := Fin.ext (by simp [hk1])
      have h2 : (⟨1, by omega⟩ : Fin L).succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp [hL2])
      rw [h1, h2, hwk, hwL] at h
      exact h
    have hnot_adj : ¬ B.Adj u v := fun hadj => by
      have hle1 : L ≤ 1 := SimpleGraph.dist_le hadj.toWalk
      omega
    have hne_uv : u ≠ v := fun heq => by
      have h0 : L = 0 := by dsimp [L]; rw [heq]; exact SimpleGraph.dist_self
      omega
    have hsu := B_adj_step sizes isClique hu_x3
    have hsv := B_adj_step sizes isClique hx3_v
    have hval : x3.1.val = 3 := by rw [hx3]; rfl
    have hu23 : u.1 = 2 ∨ u.1 = 3 := by simp only [Fin.ext_iff]; omega
    have hv23 : v.1 = 2 ∨ v.1 = 3 := by simp only [Fin.ext_iff]; omega
    rcases hu23 with hu2 | hu3 <;> rcases hv23 with hv2 | hv3
    · refine ⟨hu2, hv2, ?_, hL2⟩
      by_contra hcl
      have hcl' : isClique 2 = true := Bool.eq_true_of_not_eq_false hcl
      exact hnot_adj ⟨hne_uv, Or.inr ⟨hu2.trans hv2.symm, hu2 ▸ hcl'⟩⟩
    · exfalso
      exact hnot_adj (B_adj_of_P4 sizes isClique (by rw [hu2, hv3]; exact P4_adj_23))
    · exfalso
      exact hnot_adj (B_adj_of_P4 sizes isClique (by rw [hu3, hv2]; exact P4_adj_23.symm))
    · exfalso
      -- Both u, v are in block 3 and adjacent to x3 (also in block 3), so isClique 3 = true -> u ~ v!
      have hcl3 : isClique 3 = true := by
        rcases hu_x3.2 with hP4 | ⟨_, hcl⟩
        · rw [hu3, hx3] at hP4; exact absurd hP4 (P4.loopless.irrefl 3)
        · rwa [hu3] at hcl
      exact hnot_adj ⟨hne_uv, Or.inr ⟨hu3.trans hv3.symm, hu3 ▸ hcl3⟩⟩

/-- For any `u, v` with `B.dist u v = 2`, a shortest path from `u` to `v` passing through a given
vertex `x` is unique (`![u, x, v]`), so `sigmaThrough B u v x ≤ 1`, and equals `1` whenever
`B.Adj u x ∧ B.Adj x v`. -/
lemma sigmaThrough_eq_one_of_dist_two {u v x : BV sizes}
    (hdist : (blowup P4 sizes isClique).dist u v = 2)
    (hux : (blowup P4 sizes isClique).Adj u x)
    (hxv : (blowup P4 sizes isClique).Adj x v) :
    sigmaThrough (blowup P4 sizes isClique) u v x = 1 := by
  classical
  let B := blowup P4 sizes isClique
  suffices aux : ∀ d : ℕ, d = 2 →
      ((Finset.univ.filter (fun w : Fin (d+1) → BV sizes =>
        w 0 = u ∧ w ⟨d,Nat.lt_succ_self _⟩ = v ∧
        ∀ j : Fin d, B.Adj (w j.castSucc) (w j.succ))).filter (passesThrough x)).card = 1 by
    exact aux _ hdist
  intro d hd
  subst d
  rw [Finset.card_eq_one]
  refine ⟨![u,x,v],?_⟩
  ext w
  simp [passesThrough, Fin.forall_fin_succ, Fin.exists_fin_succ, funext_iff, B]
  grind

lemma B_not_betweennessUniform (hpos : ∀ i, 0 < sizes i) :
    ¬ IsBetweennessUniform (blowup P4 sizes isClique) := by
  intro hunif
  set B := blowup P4 sizes isClique
  let x1 : BV sizes := ⟨1, ⟨0, hpos 1⟩⟩
  let x3 : BV sizes := ⟨3, ⟨0, hpos 3⟩⟩
  let u0 : BV sizes := ⟨0, ⟨0, hpos 0⟩⟩
  let v2 : BV sizes := ⟨2, ⟨0, hpos 2⟩⟩
  have heq := hunif x3 x1
  -- Show `betweenness B x3 < betweenness B x1` pointwise over `(u, v)`
  let term (x u v : BV sizes) : ℚ :=
    if u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ 0 < sigma B u v then
      (sigmaThrough B u v x : ℚ) / (sigma B u v : ℚ)
    else 0
  have hterm_le : ∀ u v : BV sizes, term x3 u v ≤ term x1 u v := by
    intro u v
    dsimp only [term]
    split_ifs with h3 h1
    · -- Both conditions hold
      by_cases hst0 : sigmaThrough B u v x3 = 0
      · rw [hst0, Nat.cast_zero, zero_div]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · have hpos3 : 0 < sigmaThrough B u v x3 := Nat.pos_of_ne_zero hst0
        classical
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos3
        rw [Finset.mem_filter] at hw
        obtain ⟨hu2, hv2, hcl2, hdist2⟩ :=
          x3_only_on_22 sizes isClique hpos (x3 := x3) rfl hw.1 hw.2
        have h1eq : sigmaThrough B u v x1 = 1 :=
          sigmaThrough_eq_one_of_dist_two sizes isClique hdist2
            (B_adj_of_P4 sizes isClique (by rw [hu2]; exact P4_adj_12.symm))
            (B_adj_of_P4 sizes isClique (by rw [hv2]; exact P4_adj_12))
        have h3eq : sigmaThrough B u v x3 = 1 :=
          sigmaThrough_eq_one_of_dist_two sizes isClique hdist2
            (B_adj_of_P4 sizes isClique (by rw [hu2]; exact P4_adj_23))
            (B_adj_of_P4 sizes isClique (by rw [hv2]; exact P4_adj_23.symm))
        rw [h1eq, h3eq]
    · -- Condition for x3 holds, condition for x1 fails -> u = x1 or v = x1 -> sigmaThrough x3 = 0!
      have hst0 : sigmaThrough B u v x3 = 0 := by
        by_contra hne0
        classical
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        rw [Finset.mem_filter] at hw
        obtain ⟨hu2, hv2, _, _⟩ :=
          x3_only_on_22 sizes isClique hpos (x3 := x3) rfl hw.1 hw.2
        apply h1
        refine ⟨?_, ?_, h3.2.2.1, h3.2.2.2⟩
        · intro he; have := congrArg Sigma.fst he; rw [hu2] at this; exact absurd this (by dsimp [x1]; decide)
        · intro he; have := congrArg Sigma.fst he; rw [hv2] at this; exact absurd this (by dsimp [x1]; decide)
      rw [hst0, Nat.cast_zero, zero_div]
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_refl 0
  -- Strict inequality at `(u0, v2)`!
  have hdist02 : B.dist u0 v2 = 2 := B_dist_eq_two_of_02 sizes isClique hpos rfl rfl
  have hst1_02 : sigmaThrough B u0 v2 x1 = 1 :=
    sigmaThrough_eq_one_of_dist_two sizes isClique hdist02
      (B_adj_of_P4 sizes isClique P4_adj_01)
      (B_adj_of_P4 sizes isClique P4_adj_12)
  have hsig_pos : 0 < sigma B u0 v2 := by
    have hle : sigmaThrough B u0 v2 x1 ≤ sigma B u0 v2 := by
      classical
      exact Finset.card_filter_le _ _
    omega
  have hst3_02 : sigmaThrough B u0 v2 x3 = 0 := by
    by_contra hne0
    classical
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    rw [Finset.mem_filter] at hw
    obtain ⟨hu2, _, _, _⟩ := x3_only_on_22 sizes isClique hpos (x3 := x3) rfl hw.1 hw.2
    exact absurd hu2 (by dsimp [u0]; decide)
  have hlt_02 : term x3 u0 v2 < term x1 u0 v2 := by
    have hu0_ne_x1 : u0 ≠ x1 := fun h => absurd (congrArg Sigma.fst h) (by dsimp [u0, x1]; decide)
    have hv2_ne_x1 : v2 ≠ x1 := fun h => absurd (congrArg Sigma.fst h) (by dsimp [v2, x1]; decide)
    have hu0_ne_v2 : u0 ≠ v2 := fun h => absurd (congrArg Sigma.fst h) (by dsimp [u0, v2]; decide)
    have ht3 : term x3 u0 v2 = 0 := by
      dsimp only [term]
      split_ifs <;> simp [hst3_02]
    have ht1 : term x1 u0 v2 = (1 : ℚ) / (sigma B u0 v2 : ℚ) := by
      dsimp only [term]
      rw [if_pos ⟨hu0_ne_x1, hv2_ne_x1, hu0_ne_v2, hsig_pos⟩, hst1_02, Nat.cast_one]
    rw [ht3, ht1]
    exact div_pos one_pos (Nat.cast_pos.mpr hsig_pos)
  have hlt : betweenness B x3 < betweenness B x1 := by
    change (∑ u : BV sizes, ∑ v : BV sizes, term x3 u v) <
      (∑ u : BV sizes, ∑ v : BV sizes, term x1 u v)
    refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v) ?_
    refine ⟨u0, Finset.mem_univ u0, ?_⟩
    exact Finset.sum_lt_sum (fun v _ => hterm_le u0 v) ⟨v2, Finset.mem_univ v2, hlt_02⟩
  exact ne_of_lt hlt heq

end BlowupP4

end OMA.P_arxiv_2105_06777

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2105_06777.main) := by
  intro h
  obtain ⟨sizes, isClique, hpos, hunif⟩ := h 4 OMA.P_arxiv_2105_06777.P4 OMA.P_arxiv_2105_06777.P4_isTree
  exact OMA.P_arxiv_2105_06777.B_not_betweennessUniform sizes isClique hpos hunif
