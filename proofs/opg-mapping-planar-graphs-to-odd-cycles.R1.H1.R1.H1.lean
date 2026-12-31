import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H1_R1

-- Credit: @ordinarybob
-- Every triangle-free graph on at most 10 vertices is 3-colorable (smallest
-- 4-chromatic triangle-free graph is the Grötzsch graph on 11 vertices),
-- hence admits a graph homomorphism to cycleGraph 3 = K_3.

namespace OpgMappingPlanar10

open SimpleGraph Finset

private def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj w u

private def TwoColorableOn {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

private def ThreeColorable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 3, ∀ u v : V, G.Adj u v → c u ≠ c v

private def IsFiveCycle {V : Type} (G : SimpleGraph V) (S : Finset V) (r : Fin 5 → V) : Prop :=
  Function.Injective r ∧ (∀ i, r i ∈ S) ∧ S.card = 5 ∧
    ∀ i j : Fin 5, G.Adj (r i) (r j) ↔ (i + 1 = j ∨ j + 1 = i)

private lemma triangleFree_of_four_le_egirth {V : Type} (G : SimpleGraph V)
    (hg : ((4 : ℕ) : ℕ∞) ≤ G.egirth) : TriangleFree G := by
  intro u v w huv hvw hwu
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hne_vw : v ≠ w := G.ne_of_adj hvw
  have hne_wu : w ≠ u := G.ne_of_adj hwu
  let p : G.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  have hp_cyc : p.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [p]⟩, ?_⟩
    · simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
      tauto
    · simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      tauto
  have hle : G.egirth ≤ (p.length : ℕ∞) := SimpleGraph.egirth_le_length hp_cyc
  have hlen : p.length = 3 := rfl
  rw [hlen] at hle
  have h43 : ((4 : ℕ) : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) := hg.trans hle
  norm_cast at h43

private lemma isFiveCycle_mem_iff {V : Type} {G : SimpleGraph V} {S : Finset V} {r : Fin 5 → V}
    (hc : IsFiveCycle G S r) {x : V} : x ∈ S ↔ ∃ i : Fin 5, r i = x := by
  classical
  have hsub : (univ.image r) ⊆ S := by
    intro y hy
    rcases mem_image.mp hy with ⟨i, _, rfl⟩
    exact hc.2.1 i
  have hcard : (univ.image r).card = S.card := by
    rw [card_image_of_injective _ hc.1, card_univ, Fintype.card_fin, hc.2.2.1]
  have heq : univ.image r = S := eq_of_subset_of_card_le hsub hcard.ge
  rw [← heq, mem_image]
  simp

private lemma isFiveCycle_of_edges {V : Type} {G : SimpleGraph V} (htf : TriangleFree G)
    {S : Finset V} {r : Fin 5 → V} (hinj : Function.Injective r) (hmem : ∀ i, r i ∈ S)
    (hcard : S.card = 5) (hedges : ∀ i : Fin 5, G.Adj (r i) (r (i + 1))) :
    IsFiveCycle G S r := by
  refine ⟨hinj, hmem, hcard, ?_⟩
  intro i j
  constructor
  · intro hadj
    by_contra hnot
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (G.loopless.irrefl _ hadj)
      | (exfalso; apply hnot; decide)
      | exact htf _ _ _ (hedges 0) (hedges 1) hadj.symm
      | exact htf _ _ _ (hedges 1) (hedges 2) hadj.symm
      | exact htf _ _ _ (hedges 2) (hedges 3) hadj.symm
      | exact htf _ _ _ (hedges 3) (hedges 4) hadj.symm
      | exact htf _ _ _ (hedges 4) (hedges 0) hadj.symm
      | exact htf _ _ _ (hedges 0) (hedges 1) hadj
      | exact htf _ _ _ (hedges 1) (hedges 2) hadj
      | exact htf _ _ _ (hedges 2) (hedges 3) hadj
      | exact htf _ _ _ (hedges 3) (hedges 4) hadj
      | exact htf _ _ _ (hedges 4) (hedges 0) hadj
  · rintro (rfl | rfl)
    · exact hedges i
    · exact (hedges j).symm

private lemma isFiveCycle_shift {V : Type} {G : SimpleGraph V} {S : Finset V} {r : Fin 5 → V}
    (hc : IsFiveCycle G S r) (k : Fin 5) : IsFiveCycle G S (fun i => r (k + i)) := by
  refine ⟨fun a b h => by have := hc.1 h; exact add_left_cancel this,
    fun i => hc.2.1 (k + i), hc.2.2.1, ?_⟩
  intro i j
  rw [hc.2.2.2]
  constructor <;> rintro (h | h)
  · left; rw [add_assoc] at h; exact add_left_cancel h
  · right; rw [add_assoc] at h; exact add_left_cancel h
  · left; rw [add_assoc, h]
  · right; rw [add_assoc, h]

private lemma twoColorableOn_of_indep_split {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S A : Finset V} (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ S \ A, ∀ y ∈ S \ A, ¬ G.Adj x y) : TwoColorableOn G S := by
  refine ⟨fun x => decide (x ∈ A), ?_⟩
  intro u hu v hv huv
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exact (hA u huA v hvA huv).elim
  · simp [huA, hvA]
  · simp [huA, hvA]
  · exact (hB u (mem_sdiff.mpr ⟨hu, huA⟩) v (mem_sdiff.mpr ⟨hv, hvA⟩) huv).elim

private lemma twoColorableOn_of_extend_deg_le_one {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {w : V}
    (hdeg : (S.filter (G.Adj w)).card ≤ 1) (h2 : TwoColorableOn G (S.erase w)) :
    TwoColorableOn G S := by
  obtain ⟨c, hc⟩ := h2
  by_cases hex : (S.filter (G.Adj w)).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hex
    refine ⟨fun x => if x = w then !c u₀ else c x, ?_⟩
    intro x hx y hy hxy
    have hneq : x ≠ y := G.ne_of_adj hxy
    by_cases hxw : x = w
    · subst hxw
      have hyS : y ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hy, hxy⟩
      have hyu : y = u₀ := Finset.card_le_one.mp hdeg _ hyS _ hu₀
      subst hyu
      simp [hneq.symm]
    · by_cases hyw : y = w
      · subst hyw
        have hxS : x ∈ S.filter (G.Adj y) := mem_filter.mpr ⟨hx, hxy.symm⟩
        have hxu : x = u₀ := Finset.card_le_one.mp hdeg _ hxS _ hu₀
        subst hxu
        simp [hxw]
      · simp only [hxw, hyw, ↓reduceIte]
        exact hc x (mem_erase.mpr ⟨hxw, hx⟩) y (mem_erase.mpr ⟨hyw, hy⟩) hxy
  · refine ⟨fun x => if x = w then true else c x, ?_⟩
    intro x hx y hy hxy
    by_cases hxw : x = w
    · subst hxw
      exact (hex ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩).elim
    · by_cases hyw : y = w
      · subst hyw
        exact (hex ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩⟩).elim
      · simp only [hxw, hyw, ↓reduceIte]
        exact hc x (mem_erase.mpr ⟨hxw, hx⟩) y (mem_erase.mpr ⟨hyw, hy⟩) hxy

private lemma indep_of_card_le_two_with_isolated {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} {u : V} (hu : u ∈ B) (hcard : B.card ≤ 2)
    (hiso : ∀ x ∈ B, ¬ G.Adj u x) : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
  intro x hx y hy hxy
  have hxu : x ≠ u := fun h => hiso y hy (h ▸ hxy)
  have hyu : y ≠ u := fun h => hiso x hx (h ▸ hxy.symm)
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have h3 : ({u, x, y} : Finset V) ⊆ B := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc3 : ({u, x, y} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hxy']
    · simp [hxu.symm, hyu.symm]
  have := card_le_card h3
  omega

private lemma twoColorableOn_of_card_le_four {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : TriangleFree G) :
    ∀ n : ℕ, n ≤ 4 → ∀ S : Finset V, S.card = n → TwoColorableOn G S := by
  intro n
  induction n with
  | zero =>
    intro _ S hS
    exact ⟨fun _ => false, fun u hu => by simp [card_eq_zero.mp hS] at hu⟩
  | succ m ih =>
    intro hm S hS
    by_cases hlow : ∃ w ∈ S, (S.filter (G.Adj w)).card ≤ 1
    · obtain ⟨w, hw, hdeg⟩ := hlow
      exact twoColorableOn_of_extend_deg_le_one hdeg
        (ih (by omega) (S.erase w) (by rw [card_erase_of_mem hw, hS]; omega))
    · push Not at hlow
      obtain ⟨u, hu⟩ : S.Nonempty := card_pos.mp (by omega)
      let A := S.filter (G.Adj u)
      have hAsub : A ⊆ S := filter_subset _ _
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
        htf u x y (mem_filter.mp hx).2 hxy (mem_filter.mp hy).2.symm
      have hAcard : 2 ≤ A.card := hlow u hu
      have huB : u ∈ S \ A := mem_sdiff.mpr ⟨hu, fun h => G.loopless.irrefl u (mem_filter.mp h).2⟩
      have hBcard : (S \ A).card ≤ 2 := by rw [card_sdiff_of_subset hAsub]; omega
      have hBind := indep_of_card_le_two_with_isolated huB hBcard (fun x hx hux =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hux⟩))
      exact twoColorableOn_of_indep_split hAind hBind

private lemma exists_fiveCycle_of_card_five {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : TriangleFree G) {S : Finset V} (hcard : S.card = 5)
    (hnot2 : ¬ TwoColorableOn G S) : ∃ r : Fin 5 → V, IsFiveCycle G S r := by
  have hdeg2 : ∀ w ∈ S, (S.filter (G.Adj w)).card = 2 := by
    intro w hw
    have hge : 2 ≤ (S.filter (G.Adj w)).card := by
      by_contra hlt
      push Not at hlt
      have h2 := twoColorableOn_of_card_le_four htf 4 (le_refl 4) (S.erase w)
        (by rw [card_erase_of_mem hw, hcard])
      exact hnot2 (twoColorableOn_of_extend_deg_le_one (by omega) h2)
    have hle : (S.filter (G.Adj w)).card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      let A := S.filter (G.Adj w)
      have hAsub : A ⊆ S := filter_subset _ _
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
        htf w x y (mem_filter.mp hx).2 hxy (mem_filter.mp hy).2.symm
      have hwB : w ∈ S \ A := mem_sdiff.mpr ⟨hw, fun h => G.loopless.irrefl w (mem_filter.mp h).2⟩
      have hAgt : 2 < A.card := hgt
      have hBcard : (S \ A).card ≤ 2 := by rw [card_sdiff_of_subset hAsub]; omega
      have hBind := indep_of_card_le_two_with_isolated hwB hBcard (fun x hx hwx =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hwx⟩))
      exact hnot2 (twoColorableOn_of_indep_split hAind hBind)
    omega
  obtain ⟨r0, hr0⟩ : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨r1, r4, h14, hN0⟩ := card_eq_two.mp (hdeg2 r0 hr0)
  have hr1 : r1 ∈ S ∧ G.Adj r0 r1 := mem_filter.mp (hN0 ▸ by simp)
  have hr4 : r4 ∈ S ∧ G.Adj r0 r4 := mem_filter.mp (hN0 ▸ by simp)
  have h01 : r0 ≠ r1 := G.ne_of_adj hr1.2
  have h04 : r0 ≠ r4 := G.ne_of_adj hr4.2
  have hn14 : ¬ G.Adj r1 r4 := fun h => htf r0 r1 r4 hr1.2 h hr4.2.symm
  have hN1_pair : ∃ r2, r2 ≠ r0 ∧ S.filter (G.Adj r1) = {r0, r2} := by
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp (hdeg2 r1 hr1.1)
    have h0in : r0 ∈ ({a, b} : Finset V) := heq ▸ mem_filter.mpr ⟨hr0, hr1.2.symm⟩
    simp only [mem_insert, mem_singleton] at h0in
    rcases h0in with rfl | rfl
    · exact ⟨b, hab.symm, heq⟩
    · exact ⟨a, hab, by rw [heq, pair_comm]⟩
  obtain ⟨r2, h20, hN1⟩ := hN1_pair
  have hr2 : r2 ∈ S ∧ G.Adj r1 r2 := mem_filter.mp (hN1 ▸ by simp)
  have h12 : r1 ≠ r2 := G.ne_of_adj hr2.2
  have h24 : r2 ≠ r4 := fun h => hn14 (h ▸ hr2.2)
  have hN4_pair : ∃ r3, r3 ≠ r0 ∧ S.filter (G.Adj r4) = {r0, r3} := by
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp (hdeg2 r4 hr4.1)
    have h0in : r0 ∈ ({a, b} : Finset V) := heq ▸ mem_filter.mpr ⟨hr0, hr4.2.symm⟩
    simp only [mem_insert, mem_singleton] at h0in
    rcases h0in with rfl | rfl
    · exact ⟨b, hab.symm, heq⟩
    · exact ⟨a, hab, by rw [heq, pair_comm]⟩
  obtain ⟨r3, h30, hN4⟩ := hN4_pair
  have hr3 : r3 ∈ S ∧ G.Adj r4 r3 := mem_filter.mp (hN4 ▸ by simp)
  have h43 : r4 ≠ r3 := G.ne_of_adj hr3.2
  have h31 : r3 ≠ r1 := fun h => hn14 (h ▸ hr3.2.symm)
  have h32 : r3 ≠ r2 := by
    intro heq
    subst r2
    let Q : Finset V := {r0, r1, r3, r4}
    have hQsub : Q ⊆ S := by
      intro z hz; simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> tauto
    have hQcard : Q.card = 4 := by
      simp only [Q]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h43.symm]
      · simp [h31.symm, h14]
      · simp [h01, h30.symm, h04]
    have hrem : (S \ Q).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hQsub]; omega)
    obtain ⟨z, hz⟩ := hrem
    have hzS := (mem_sdiff.mp hz).1
    have hzQ := (mem_sdiff.mp hz).2
    have hNz : (S.filter (G.Adj z)).card = 2 := hdeg2 z hzS
    have hNz_sub : S.filter (G.Adj z) ⊆ {z} := by
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hzy := (mem_filter.mp hy).2
      have hnotQ : y ∉ Q := by
        intro hyQ
        have hzmem : z ∈ S.filter (G.Adj y) := mem_filter.mpr ⟨hzS, hzy.symm⟩
        simp only [Q, mem_insert, mem_singleton] at hyQ
        rcases hyQ with hy | hy | hy | hy <;> rw [hy] at hzmem
        · rw [hN0] at hzmem; simp only [mem_insert, mem_singleton] at hzmem
          apply hzQ; simp only [Q, mem_insert, mem_singleton]; tauto
        · rw [hN1] at hzmem; simp only [mem_insert, mem_singleton] at hzmem
          apply hzQ; simp only [Q, mem_insert, mem_singleton]; tauto
        · have hN3 : S.filter (G.Adj r3) = {r1, r4} := by
            apply (eq_of_subset_of_card_le _ _).symm
            · intro a ha; simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact mem_filter.mpr ⟨hr1.1, hr2.2.symm⟩
              · exact mem_filter.mpr ⟨hr4.1, hr3.2.symm⟩
            · rw [hdeg2 r3 hr3.1, card_pair h14]
          rw [hN3] at hzmem; simp only [mem_insert, mem_singleton] at hzmem
          apply hzQ; simp only [Q, mem_insert, mem_singleton]; tauto
        · rw [hN4] at hzmem; simp only [mem_insert, mem_singleton] at hzmem
          apply hzQ; simp only [Q, mem_insert, mem_singleton]; tauto
      have hSQ : S \ Q = {z} := eq_singleton_iff_unique_mem.mpr ⟨hz, fun a ha => by
        have h1 : (S \ Q).card = 1 := by rw [card_sdiff_of_subset hQsub]; omega
        exact Finset.card_le_one.mp h1.le _ ha _ hz⟩
      exact hSQ ▸ mem_sdiff.mpr ⟨hyS, hnotQ⟩
    have := card_le_card hNz_sub
    simp [hNz] at this
  have h23 : G.Adj r2 r3 := by
    obtain ⟨a, b, hab, hN2⟩ := card_eq_two.mp (hdeg2 r2 hr2.1)
    have h1in : r1 ∈ ({a, b} : Finset V) := hN2 ▸ mem_filter.mpr ⟨hr1.1, hr2.2.symm⟩
    have hother : ∃ x ∈ S, G.Adj r2 x ∧ x ≠ r1 := by
      simp only [mem_insert, mem_singleton] at h1in
      rcases h1in with rfl | rfl
      · have hb : b ∈ S.filter (G.Adj r2) := by rw [hN2]; simp
        have hb' := mem_filter.mp hb
        exact ⟨b, hb'.1, hb'.2, hab.symm⟩
      · have ha : a ∈ S.filter (G.Adj r2) := by rw [hN2]; simp
        have ha' := mem_filter.mp ha
        exact ⟨a, ha'.1, ha'.2, hab⟩
    obtain ⟨x, hxS, h2x, hx1⟩ := hother
    have hS5 : S = {r0, r1, r2, r3, r4} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> tauto
      · rw [hcard, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_singleton]
        · simp [h43.symm]
        · simp [h32.symm, h24]
        · simp [h12, h31.symm, h14]
        · simp [h01, h20.symm, h30.symm, h04]
    rw [hS5] at hxS
    simp only [mem_insert, mem_singleton] at hxS
    rcases hxS with hx | hx | hx | hx | hx
    · rw [hx] at h2x; exact False.elim (htf r0 r1 r2 hr1.2 hr2.2 h2x)
    · exact (hx1 hx).elim
    · rw [hx] at h2x; exact False.elim (G.loopless.irrefl r2 h2x)
    · rw [hx] at h2x; exact h2x
    · rw [hx] at h2x
      have h2in : r2 ∈ S.filter (G.Adj r4) := mem_filter.mpr ⟨hr2.1, h2x.symm⟩
      rw [hN4] at h2in; simp only [mem_insert, mem_singleton] at h2in
      rcases h2in with h | h <;> tauto
  let r : Fin 5 → V := ![r0, r1, r2, r3, r4]
  refine ⟨r, isFiveCycle_of_edges htf ?_ ?_ hcard ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> tauto
  · intro i; fin_cases i <;> simp [r, hr0, hr1.1, hr2.1, hr3.1, hr4.1]
  · intro i; fin_cases i <;> simp [r, hr1.2, hr2.2, h23, hr3.2.symm, hr4.2.symm]

private lemma exists_fiveCycle_subset_of_card_six {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : TriangleFree G) {R : Finset V} (hcard : R.card = 6)
    (hnot2 : ¬ TwoColorableOn G R) :
    ∃ C ⊆ R, ∃ r : Fin 5 → V, IsFiveCycle G C r := by
  by_cases hlow : ∃ w ∈ R, (R.filter (G.Adj w)).card ≤ 1
  · obtain ⟨w, hw, hdeg⟩ := hlow
    have hnot5 : ¬ TwoColorableOn G (R.erase w) := fun h2 =>
      hnot2 (twoColorableOn_of_extend_deg_le_one hdeg h2)
    obtain ⟨r, hr⟩ := exists_fiveCycle_of_card_five htf (by rw [card_erase_of_mem hw, hcard]) hnot5
    exact ⟨R.erase w, erase_subset _ _, r, hr⟩
  · push Not at hlow
    by_cases hhi : ∃ x ∈ R, 3 ≤ (R.filter (G.Adj x)).card
    · obtain ⟨x, hx, hx3⟩ := hhi
      let A := R.filter (G.Adj x)
      have hAsub : A ⊆ R := filter_subset _ _
      have hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv huv =>
        htf x u v (mem_filter.mp hu).2 huv (mem_filter.mp hv).2.symm
      have hBnotind : ¬ (∀ u ∈ R \ A, ∀ v ∈ R \ A, ¬ G.Adj u v) := fun hBind =>
        hnot2 (twoColorableOn_of_indep_split hAind hBind)
      push Not at hBnotind
      obtain ⟨y, hyB, z, hzB, hyz⟩ := hBnotind
      have hyR := (mem_sdiff.mp hyB).1
      have hzR := (mem_sdiff.mp hzB).1
      have hyx : y ≠ x := fun h => (mem_sdiff.mp hzB).2 (mem_filter.mpr ⟨hzR, h ▸ hyz⟩)
      have hzx : z ≠ x := fun h => (mem_sdiff.mp hyB).2 (mem_filter.mpr ⟨hyR, h ▸ hyz.symm⟩)
      have hyz_ne : y ≠ z := G.ne_of_adj hyz
      have hxB : x ∈ R \ A := mem_sdiff.mpr ⟨hx, fun h => G.loopless.irrefl x (mem_filter.mp h).2⟩
      have hBeq : R \ A = {x, y, z} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        · have hA3 : 3 ≤ A.card := hx3
          rw [card_sdiff_of_subset hAsub, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · omega
          · simp [hyz_ne]
          · simp [hyx.symm, hzx.symm]
      have hyA : ∃ a ∈ A, G.Adj y a := by
        by_contra hno; push Not at hno
        have hsub : R.filter (G.Adj y) ⊆ {z} := by
          intro t ht
          have htR := (mem_filter.mp ht).1
          have hyt := (mem_filter.mp ht).2
          have htB : t ∈ R \ A := mem_sdiff.mpr ⟨htR, fun htA => hno t htA hyt⟩
          rw [hBeq] at htB; simp only [mem_insert, mem_singleton] at htB ⊢
          rcases htB with ht | ht | ht
          · rw [ht] at hyt; exact ((mem_sdiff.mp hyB).2 (mem_filter.mpr ⟨hyR, hyt.symm⟩)).elim
          · rw [ht] at hyt; exact False.elim (G.loopless.irrefl y hyt)
          · exact ht
        have hc1 := card_le_card hsub
        simp only [card_singleton] at hc1
        have hc2 := hlow y hyR
        omega
      have hzA : ∃ b ∈ A, G.Adj z b := by
        by_contra hno; push Not at hno
        have hsub : R.filter (G.Adj z) ⊆ {y} := by
          intro t ht
          have htR := (mem_filter.mp ht).1
          have hzt := (mem_filter.mp ht).2
          have htB : t ∈ R \ A := mem_sdiff.mpr ⟨htR, fun htA => hno t htA hzt⟩
          rw [hBeq] at htB; simp only [mem_insert, mem_singleton] at htB ⊢
          rcases htB with ht | ht | ht
          · rw [ht] at hzt; exact ((mem_sdiff.mp hzB).2 (mem_filter.mpr ⟨hzR, hzt.symm⟩)).elim
          · exact ht
          · rw [ht] at hzt; exact False.elim (G.loopless.irrefl z hzt)
        have hc1 := card_le_card hsub
        simp only [card_singleton] at hc1
        have hc2 := hlow z hzR
        omega
      obtain ⟨a, haA, hya⟩ := hyA
      obtain ⟨b, hbA, hzb⟩ := hzA
      have hab : a ≠ b := fun h => htf y z a hyz (h ▸ hzb) hya.symm
      have haR := (mem_filter.mp haA).1
      have hxa := (mem_filter.mp haA).2
      have hbR := (mem_filter.mp hbA).1
      have hxb := (mem_filter.mp hbA).2
      have ha_ne_x : a ≠ x := G.ne_of_adj hxa.symm
      have hb_ne_x : b ≠ x := G.ne_of_adj hxb.symm
      have ha_ne_y : a ≠ y := G.ne_of_adj hya.symm
      have hb_ne_y : b ≠ y := fun h => (mem_sdiff.mp hyB).2 (h ▸ hbA)
      have ha_ne_z : a ≠ z := fun h => (mem_sdiff.mp hzB).2 (h ▸ haA)
      have hb_ne_z : b ≠ z := G.ne_of_adj hzb.symm
      let C : Finset V := {x, a, y, z, b}
      let r : Fin 5 → V := ![x, a, y, z, b]
      have hCsub : C ⊆ R := by
        intro t ht; simp only [C, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hCcard : C.card = 5 := by
        simp only [C]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_singleton]
        · simp [hb_ne_z.symm]
        · simp [hyz_ne, hb_ne_y.symm]
        · simp [ha_ne_y, ha_ne_z, hab]
        · simp [ha_ne_x.symm, hyx.symm, hzx.symm, hb_ne_x.symm]
      refine ⟨C, hCsub, r, isFiveCycle_of_edges htf ?_ ?_ hCcard ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> tauto
      · intro i; fin_cases i <;> simp [r, C]
      · intro i; fin_cases i <;> simp [r, hxa, hya.symm, hyz, hzb, hxb.symm]
    · push Not at hhi
      exfalso
      apply hnot2
      have hdeg2 : ∀ w ∈ R, (R.filter (G.Adj w)).card = 2 := fun w hw => by
        have := hlow w hw; have := hhi w hw; omega
      obtain ⟨x0, hx0⟩ : R.Nonempty := card_pos.mp (by omega)
      obtain ⟨x1, x5, h15, hN0⟩ := card_eq_two.mp (hdeg2 x0 hx0)
      have hx1 : x1 ∈ R ∧ G.Adj x0 x1 := mem_filter.mp (hN0 ▸ by simp)
      have hx5 : x5 ∈ R ∧ G.Adj x0 x5 := mem_filter.mp (hN0 ▸ by simp)
      have h01 : x0 ≠ x1 := G.ne_of_adj hx1.2
      have h05 : x0 ≠ x5 := G.ne_of_adj hx5.2
      have hn15 : ¬ G.Adj x1 x5 := fun h => htf x0 x1 x5 hx1.2 h hx5.2.symm
      have hN1_ex : ∃ x2, x2 ≠ x0 ∧ R.filter (G.Adj x1) = {x0, x2} := by
        obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp (hdeg2 x1 hx1.1)
        have h0in : x0 ∈ ({a, b} : Finset V) := heq ▸ mem_filter.mpr ⟨hx0, hx1.2.symm⟩
        simp only [mem_insert, mem_singleton] at h0in
        rcases h0in with rfl | rfl
        · exact ⟨b, hab.symm, heq⟩
        · exact ⟨a, hab, by rw [heq, pair_comm]⟩
      obtain ⟨x2, h20, hN1⟩ := hN1_ex
      have hx2 : x2 ∈ R ∧ G.Adj x1 x2 := mem_filter.mp (hN1 ▸ by simp)
      have h12 : x1 ≠ x2 := G.ne_of_adj hx2.2
      have h25 : x2 ≠ x5 := fun h => hn15 (h ▸ hx2.2)
      have hN5_ex : ∃ x4, x4 ≠ x0 ∧ R.filter (G.Adj x5) = {x0, x4} := by
        obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp (hdeg2 x5 hx5.1)
        have h0in : x0 ∈ ({a, b} : Finset V) := heq ▸ mem_filter.mpr ⟨hx0, hx5.2.symm⟩
        simp only [mem_insert, mem_singleton] at h0in
        rcases h0in with rfl | rfl
        · exact ⟨b, hab.symm, heq⟩
        · exact ⟨a, hab, by rw [heq, pair_comm]⟩
      obtain ⟨x4, h40, hN5⟩ := hN5_ex
      have hx4 : x4 ∈ R ∧ G.Adj x5 x4 := mem_filter.mp (hN5 ▸ by simp)
      have h54 : x5 ≠ x4 := G.ne_of_adj hx4.2
      have h41 : x4 ≠ x1 := fun h => hn15 (h ▸ hx4.2.symm)
      have h24 : x2 ≠ x4 := by
        intro heq; subst heq
        let Q : Finset V := {x0, x1, x2, x5}
        have hQsub : Q ⊆ R := by
          intro t ht; simp only [Q, mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> tauto
        have hQcard : Q.card = 4 := by
          simp only [Q]
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h25]
          · simp [h12, h15]
          · simp [h01, h20.symm, h05]
        have hN2 : R.filter (G.Adj x2) = {x1, x5} := by
          apply (eq_of_subset_of_card_le _ _).symm
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact mem_filter.mpr ⟨hx1.1, hx2.2.symm⟩
            · exact mem_filter.mpr ⟨hx5.1, hx4.2.symm⟩
          · rw [hdeg2 x2 hx2.1, card_pair h15]
        obtain ⟨u, hu⟩ : (R \ Q).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hQsub]; omega)
        have huR := (mem_sdiff.mp hu).1
        have hNu_sub : R.filter (G.Adj u) ⊆ (R \ Q).erase u := by
          intro y hy
          have hyR := (mem_filter.mp hy).1
          have huy := (mem_filter.mp hy).2
          refine mem_erase.mpr ⟨G.ne_of_adj huy.symm, mem_sdiff.mpr ⟨hyR, ?_⟩⟩
          intro hyQ
          have humem : u ∈ R.filter (G.Adj y) := mem_filter.mpr ⟨huR, huy.symm⟩
          simp only [Q, mem_insert, mem_singleton] at hyQ
          have huQ := (mem_sdiff.mp hu).2
          rcases hyQ with rfl | rfl | rfl | rfl
          · rw [hN0] at humem; simp only [mem_insert, mem_singleton] at humem
            apply huQ; simp only [Q, mem_insert, mem_singleton]; tauto
          · rw [hN1] at humem; simp only [mem_insert, mem_singleton] at humem
            apply huQ; simp only [Q, mem_insert, mem_singleton]; tauto
          · rw [hN2] at humem; simp only [mem_insert, mem_singleton] at humem
            apply huQ; simp only [Q, mem_insert, mem_singleton]; tauto
          · rw [hN5] at humem; simp only [mem_insert, mem_singleton] at humem
            apply huQ; simp only [Q, mem_insert, mem_singleton]; tauto
        have h1 := card_le_card hNu_sub
        rw [hdeg2 u huR, card_erase_of_mem hu, card_sdiff_of_subset hQsub] at h1
        omega
      let P5 : Finset V := {x0, x1, x2, x4, x5}
      have hP5sub : P5 ⊆ R := by
        intro t ht; simp only [P5, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> tauto
      have hP5card : P5.card = 5 := by
        simp only [P5]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_singleton]
        · simp [h54.symm]
        · simp [h24, h25]
        · simp [h12, h41.symm, h15]
        · simp [h01, h20.symm, h40.symm, h05]
      obtain ⟨x3, hx3⟩ : (R \ P5).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hP5sub]; omega)
      have hx3R := (mem_sdiff.mp hx3).1
      have hx3P := (mem_sdiff.mp hx3).2
      have hRP5 : R \ P5 = {x3} := eq_singleton_iff_unique_mem.mpr ⟨hx3, fun t ht =>
        Finset.card_le_one.mp (by rw [card_sdiff_of_subset hP5sub]; omega) _ ht _ hx3⟩
      have hN3_sub : R.filter (G.Adj x3) ⊆ {x2, x4} := by
        intro y hy
        have hyR := (mem_filter.mp hy).1
        have h3y := (mem_filter.mp hy).2
        have hyP5 : y ∈ P5 := by
          by_contra hny
          have hy3 : y ∈ ({x3} : Finset V) := hRP5 ▸ mem_sdiff.mpr ⟨hyR, hny⟩
          exact G.loopless.irrefl x3 (mem_singleton.mp hy3 ▸ h3y)
        simp only [P5, mem_insert, mem_singleton] at hyP5
        simp only [mem_insert, mem_singleton]
        rcases hyP5 with hy | hy | hy | hy | hy
        · exfalso; rw [hy] at h3y; have h := mem_filter.mpr ⟨hx3R, h3y.symm⟩
          rw [hN0] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with h | h <;> exact hx3P (by simp [P5, h])
        · exfalso; rw [hy] at h3y; have h := mem_filter.mpr ⟨hx3R, h3y.symm⟩
          rw [hN1] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with h | h <;> exact hx3P (by simp [P5, h])
        · left; exact hy
        · right; exact hy
        · exfalso; rw [hy] at h3y; have h := mem_filter.mpr ⟨hx3R, h3y.symm⟩
          rw [hN5] at h; simp only [mem_insert, mem_singleton] at h
          rcases h with h | h <;> exact hx3P (by simp [P5, h])
      have hN3 : R.filter (G.Adj x3) = {x2, x4} :=
        eq_of_subset_of_card_le hN3_sub (by rw [hdeg2 x3 hx3R, card_pair h24])
      have h32 : G.Adj x3 x2 := (mem_filter.mp (by rw [hN3]; simp)).2
      have h34 : G.Adj x3 x4 := (mem_filter.mp (by rw [hN3]; simp)).2
      have hN2 : R.filter (G.Adj x2) = {x1, x3} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨hx1.1, hx2.2.symm⟩
          · exact mem_filter.mpr ⟨hx3R, h32.symm⟩
        · have h13 : x1 ≠ x3 := fun h => hx3P (h ▸ by simp [P5])
          rw [hdeg2 x2 hx2.1, card_pair h13]
      have hN4 : R.filter (G.Adj x4) = {x3, x5} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨hx3R, h34.symm⟩
          · exact mem_filter.mpr ⟨hx5.1, hx4.2.symm⟩
        · have h35 : x3 ≠ x5 := fun h => hx3P (h ▸ by simp [P5])
          rw [hdeg2 x4 hx4.1, card_pair h35]
      have hAB : ∀ a ∈ ({x0, x2, x4} : Finset V), ∀ b ∈ ({x1, x3, x5} : Finset V), a ≠ b := by
        intro a ha b hb hab
        subst hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h
        · exact h01 h
        · exact hx3P (h ▸ by simp [P5])
        · exact h05 h
        · exact h12 h.symm
        · exact hx3P (h ▸ by simp [P5])
        · exact h25 h
        · exact h41 h
        · exact hx3P (h ▸ by simp [P5])
        · exact h54 h.symm
      refine twoColorableOn_of_indep_split (A := {x0, x2, x4}) ?_ ?_
      · intro u hu v hv huv
        have hv' := hv
        simp only [mem_insert, mem_singleton] at hu hv'
        have hvR : v ∈ R := by
          rcases hv' with rfl | rfl | rfl
          · exact hx0
          · exact hx2.1
          · exact hx4.1
        have hvm : v ∈ R.filter (G.Adj u) := mem_filter.mpr ⟨hvR, huv⟩
        have hvB : v ∈ ({x1, x3, x5} : Finset V) := by
          rcases hu with rfl | rfl | rfl
          · rw [hN0] at hvm; simp only [mem_insert, mem_singleton] at hvm ⊢
            rcases hvm with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
          · rw [hN2] at hvm; simp only [mem_insert, mem_singleton] at hvm ⊢
            rcases hvm with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          · rw [hN4] at hvm; simp only [mem_insert, mem_singleton] at hvm ⊢
            rcases hvm with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
        exact hAB v hv v hvB rfl
      · intro u hu v hv huv
        have huR := (mem_sdiff.mp hu).1
        have hvR := (mem_sdiff.mp hv).1
        have hmemB : ∀ t ∈ R \ ({x0, x2, x4} : Finset V), t ∈ ({x1, x3, x5} : Finset V) := by
          intro t ht
          have htR := (mem_sdiff.mp ht).1
          have htA := (mem_sdiff.mp ht).2
          by_cases htP : t ∈ P5
          · simp only [P5, mem_insert, mem_singleton] at htP
            simp only [mem_insert, mem_singleton, not_or] at htA
            simp only [mem_insert, mem_singleton]
            rcases htP with h | h | h | h | h
            · exact (htA.1 h).elim
            · exact Or.inl h
            · exact (htA.2.1 h).elim
            · exact (htA.2.2 h).elim
            · exact Or.inr (Or.inr h)
          · have h3 : t ∈ ({x3} : Finset V) := hRP5 ▸ mem_sdiff.mpr ⟨htR, htP⟩
            simp only [mem_insert, mem_singleton]
            exact Or.inr (Or.inl (mem_singleton.mp h3))
        have huB := hmemB u hu
        have hvB := hmemB v hv
        have hvm : v ∈ R.filter (G.Adj u) := mem_filter.mpr ⟨hvR, huv⟩
        have hvA : v ∈ ({x0, x2, x4} : Finset V) := by
          simp only [mem_insert, mem_singleton] at huB
          rcases huB with rfl | rfl | rfl
          · rw [hN1] at hvm; simp only [mem_insert, mem_singleton] at hvm ⊢
            rcases hvm with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          · rw [hN3] at hvm; simp only [mem_insert, mem_singleton] at hvm ⊢
            rcases hvm with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
          · rw [hN5] at hvm; simp only [mem_insert, mem_singleton] at hvm ⊢
            rcases hvm with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
        exact hAB v hvA v hvB rfl

private lemma threeColorable_of_twoColorable_rest {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : TriangleFree G) (v : V)
    (h2 : TwoColorableOn G ((univ.erase v) \ (univ.filter (G.Adj v)))) :
    ThreeColorable G := by
  obtain ⟨c, hc⟩ := h2
  let N := univ.filter (G.Adj v)
  let R := (univ.erase v) \ N
  refine ⟨fun x => if x ∈ N then 0 else if x = v then 1 else if c x then 1 else 2, ?_⟩
  intro x y hxy
  by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
  · exact (htf v x y (mem_filter.mp hxN).2 hxy (mem_filter.mp hyN).2.symm).elim
  · simp only [hxN, hyN, ↓reduceIte]
    split_ifs <;> decide
  · simp only [hxN, hyN, ↓reduceIte]
    split_ifs <;> decide
  · by_cases hxv : x = v
    · subst hxv; exact (hyN (mem_filter.mpr ⟨mem_univ _, hxy⟩)).elim
    · by_cases hyv : y = v
      · subst hyv; exact (hxN (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)).elim
      · have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, mem_univ _⟩, hxN⟩
        have hyR : y ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyv, mem_univ _⟩, hyN⟩
        have hne := hc x hxR y hyR hxy
        simp only [hxN, hyN, hxv, hyv, ↓reduceIte]
        cases hcx : c x <;> cases hcy : c y <;> simp_all

private lemma threeColorable_of_card_le_ten :
    ∀ n : ℕ, n ≤ 10 → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = n → TriangleFree G → ThreeColorable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ G _ hcard htf
    by_cases hlow : ∃ v : V, (univ.filter (G.Adj v)).card ≤ 2
    · obtain ⟨v, hv⟩ := hlow
      let V' := {x : V // x ≠ v}
      let G' : SimpleGraph V' := G.comap Subtype.val
      have hcard' : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card V' = (univ.erase v).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [h1, card_erase_of_mem (mem_univ v), card_univ, hcard]
      have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      have htf' : TriangleFree G' := fun a b c hab hbc hca => htf a.1 b.1 c.1 hab hbc hca
      obtain ⟨c', hc'⟩ := ih (n - 1) (by omega) (by omega) V' G' hcard' htf'
      let used : Finset (Fin 3) := (univ.filter (G.Adj v)).attach.image
        (fun u => c' ⟨u.1, G.ne_of_adj (mem_filter.mp u.2).2.symm⟩)
      have hlt : used.card < (univ : Finset (Fin 3)).card := by
        calc used.card ≤ (univ.filter (G.Adj v)).attach.card := card_image_le
          _ = (univ.filter (G.Adj v)).card := card_attach
          _ ≤ 2 := hv
          _ < 3 := by decide
          _ = (univ : Finset (Fin 3)).card := by simp
      obtain ⟨colv, _, hcolv⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨fun x => if hx : x = v then colv else c' ⟨x, hx⟩, ?_⟩
      intro x y hxy
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := G.ne_of_adj hxy.symm
        simp only [↓reduceDIte, hyv]
        intro heq
        apply hcolv
        refine mem_image.mpr ⟨⟨y, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩, mem_attach _ _, heq.symm⟩
      · by_cases hyv : y = v
        · subst hyv
          simp only [hxv, ↓reduceDIte]
          intro heq
          apply hcolv
          refine mem_image.mpr ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hxy.symm⟩⟩, mem_attach _ _, heq⟩
        · simp only [hxv, hyv, ↓reduceDIte]
          exact hc' ⟨x, hxv⟩ ⟨y, hyv⟩ hxy
    · push Not at hlow
      by_cases hn0 : n = 0
      · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
        exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
      by_cases hdeg4 : ∃ v : V, 4 ≤ (univ.filter (G.Adj v)).card
      · obtain ⟨v, hv4⟩ := hdeg4
        let N := univ.filter (G.Adj v)
        let R := (univ.erase v) \ N
        have hNsub : N ⊆ univ.erase v := fun x hx =>
          mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2.symm, mem_univ _⟩
        have hRcard : R.card + N.card + 1 = n := by
          have h1 : R.card = (univ.erase v).card - N.card := card_sdiff_of_subset hNsub
          have h2 : (univ.erase v).card = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, hcard]
          have h3 : N.card ≤ (univ.erase v).card := card_le_card hNsub
          omega
        by_cases h2R : TwoColorableOn G R
        · exact threeColorable_of_twoColorable_rest htf v h2R
        · have hN4ge : 4 ≤ N.card := hv4
          have hR5 : R.card = 5 := by
            by_contra hne
            exact h2R (twoColorableOn_of_card_le_four htf R.card (by omega) R rfl)
          have hN4 : N.card = 4 := by omega
          obtain ⟨r, hr⟩ := exists_fiveCycle_of_card_five htf hR5 h2R
          let bad := univ.filter (fun k : Fin 5 => ∃ u ∈ N, G.Adj u (r k) ∧ G.Adj u (r (k + 2)))
          have hbad_lt : bad.card < (univ : Finset (Fin 5)).card := by
            have hle : bad.card ≤ N.card := by
              choose f hf using fun (k : {k // k ∈ bad}) => (mem_filter.mp k.2).2
              have hfinj : Function.Injective f := by
                intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hfeq
                apply Subtype.ext
                by_contra hne
                have h1 := hf ⟨k1, hk1⟩
                have h2 := hf ⟨k2, hk2⟩
                rw [← hfeq] at h2
                have hn_adj : ∀ a b : Fin 5, G.Adj (f ⟨k1, hk1⟩) (r a) →
                    G.Adj (f ⟨k1, hk1⟩) (r b) → ¬ (a + 1 = b ∨ b + 1 = a) := fun a b ha hb h =>
                  htf (f ⟨k1, hk1⟩) (r a) (r b) ha ((hr.2.2.2 a b).mpr h) hb.symm
                have h1a := h1.2.1
                have h1b := h1.2.2
                have h2a := h2.2.1
                have h2b := h2.2.2
                fin_cases k1 <;> fin_cases k2 <;> dsimp only at h1a h1b h2a h2b hne
                all_goals
                  first
                  | exact (hne rfl).elim
                  | exact hn_adj _ _ h1a h2a (by decide)
                  | exact hn_adj _ _ h1a h2b (by decide)
                  | exact hn_adj _ _ h1b h2a (by decide)
              have himg : (bad.attach.image f) ⊆ N := by
                intro u hu; rcases mem_image.mp hu with ⟨k, _, rfl⟩; exact (hf k).1
              calc bad.card = bad.attach.card := card_attach.symm
                _ = (bad.attach.image f).card := (card_image_of_injective _ hfinj).symm
                _ ≤ N.card := card_le_card himg
            rw [card_univ, Fintype.card_fin]
            omega
          obtain ⟨k0, _, hk0⟩ := exists_mem_notMem_of_card_lt_card hbad_lt
          have hnobad : ∀ u ∈ N, ¬ (G.Adj u (r k0) ∧ G.Adj u (r (k0 + 2))) := by
            intro u hu h; exact hk0 (mem_filter.mpr ⟨mem_univ _, u, hu, h⟩)
          let s : Fin 5 → V := fun i => r (k0 + i)
          have hs : IsFiveCycle G R s := isFiveCycle_shift hr k0
          have hnobad' : ∀ u ∈ N, ¬ (G.Adj u (s 0) ∧ G.Adj u (s 2)) := by
            intro u hu; simpa [s] using hnobad u hu
          let colC : Fin 5 → Fin 3 := ![0, 2, 1, 0, 1]
          refine ⟨fun x =>
            if x = v then 2
            else if x ∈ N then if G.Adj x (s 0) ∨ G.Adj x (s 3) then 1 else 0
            else if hR : x ∈ R then colC ((isFiveCycle_mem_iff hs).mp hR).choose
            else 0, ?_⟩
          have hN_no_both : ∀ u ∈ N, (G.Adj u (s 0) ∨ G.Adj u (s 3)) →
              ¬ (G.Adj u (s 2) ∨ G.Adj u (s 4)) := by
            intro u hu h03 h24
            rcases h03 with h0 | h3 <;> rcases h24 with h2 | h4
            · exact hnobad' u hu ⟨h0, h2⟩
            · exact htf u (s 0) (s 4) h0 ((hs.2.2.2 0 4).mpr (by decide)) h4.symm
            · exact htf u (s 3) (s 2) h3 ((hs.2.2.2 3 2).mpr (by decide)) h2.symm
            · exact htf u (s 3) (s 4) h3 ((hs.2.2.2 3 4).mpr (by decide)) h4.symm
          have hchoose : ∀ (i : Fin 5) (h : s i ∈ R), ((isFiveCycle_mem_iff hs).mp h).choose = i :=
            fun i h => hs.1 ((isFiveCycle_mem_iff hs).mp h).choose_spec
          have hpart : ∀ x : V, x = v ∨ x ∈ N ∨ x ∈ R := fun x => by
            by_cases hvx : x = v
            · left; exact hvx
            · by_cases hxN : x ∈ N
              · right; left; exact hxN
              · right; right; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx, mem_univ _⟩, hxN⟩
          have hdisj_vN : v ∉ N := fun h => G.loopless.irrefl v (mem_filter.mp h).2
          have hdisj_vR : v ∉ R := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
          have hdisj_NR : ∀ x ∈ N, x ∉ R := fun x hx hR => (mem_sdiff.mp hR).2 hx
          intro x y hxy
          rcases hpart x with rfl | hxN | hxR <;> rcases hpart y with rfl | hyN | hyR
          · exact (G.loopless.irrefl _ hxy).elim
          · have hyv : y ≠ x := G.ne_of_adj hxy.symm
            simp only [↓reduceIte, hyv, hyN]; split_ifs <;> decide
          · exact ((mem_sdiff.mp hyR).2 (mem_filter.mpr ⟨mem_univ _, hxy⟩)).elim
          · have hxv : x ≠ y := G.ne_of_adj hxy
            simp only [↓reduceIte, hxv, hxN]; split_ifs <;> decide
          · exact (htf v x y (mem_filter.mp hxN).2 hxy (mem_filter.mp hyN).2.symm).elim
          · obtain ⟨j, rfl⟩ := (isFiveCycle_mem_iff hs).mp hyR
            have hxv : x ≠ v := fun h => hdisj_vN (h ▸ hxN)
            have hyv : s j ≠ v := fun h => hdisj_vR (h ▸ hyR)
            have hyN : s j ∉ N := fun h => hdisj_NR _ h hyR
            simp only [hxv, hxN, hyv, hyN, hyR, ↓reduceIte, ↓reduceDIte, hchoose j hyR]
            fin_cases j <;> dsimp only at hxy
            · have h0 : G.Adj x (s 0) := hxy; simp [colC, h0]
            · simp only [colC]; split_ifs <;> decide
            · have hnot : ¬ (G.Adj x (s 0) ∨ G.Adj x (s 3)) := fun h => hN_no_both x hxN h (Or.inl hxy)
              simp [colC, hnot]
            · have h3 : G.Adj x (s 3) := hxy; simp [colC, h3]
            · have hnot : ¬ (G.Adj x (s 0) ∨ G.Adj x (s 3)) := fun h => hN_no_both x hxN h (Or.inr hxy)
              simp [colC, hnot]
          · exact ((mem_sdiff.mp hxR).2 (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)).elim
          · obtain ⟨i, rfl⟩ := (isFiveCycle_mem_iff hs).mp hxR
            have hxv : s i ≠ v := fun h => hdisj_vR (h ▸ hxR)
            have hxN : s i ∉ N := fun h => hdisj_NR _ h hxR
            have hyv : y ≠ v := fun h => hdisj_vN (h ▸ hyN)
            simp only [hxv, hxN, hxR, hyv, hyN, ↓reduceIte, ↓reduceDIte, hchoose i hxR]
            fin_cases i <;> dsimp only at hxy
            · have h0 : G.Adj y (s 0) := hxy.symm; simp [colC, h0]
            · simp only [colC]; split_ifs <;> decide
            · have hnot : ¬ (G.Adj y (s 0) ∨ G.Adj y (s 3)) := fun h => hN_no_both y hyN h (Or.inl hxy.symm)
              simp [colC, hnot]
            · have h3 : G.Adj y (s 3) := hxy.symm; simp [colC, h3]
            · have hnot : ¬ (G.Adj y (s 0) ∨ G.Adj y (s 3)) := fun h => hN_no_both y hyN h (Or.inr hxy.symm)
              simp [colC, hnot]
          · obtain ⟨i, rfl⟩ := (isFiveCycle_mem_iff hs).mp hxR
            obtain ⟨j, rfl⟩ := (isFiveCycle_mem_iff hs).mp hyR
            have hxv : s i ≠ v := fun h => hdisj_vR (h ▸ hxR)
            have hxN : s i ∉ N := fun h => hdisj_NR _ h hxR
            have hyv : s j ≠ v := fun h => hdisj_vR (h ▸ hyR)
            have hyN : s j ∉ N := fun h => hdisj_NR _ h hyR
            simp only [hxv, hxN, hxR, hyv, hyN, hyR, ↓reduceIte, ↓reduceDIte,
              hchoose i hxR, hchoose j hyR]
            have hij := (hs.2.2.2 i j).mp hxy
            fin_cases i <;> fin_cases j <;> simp [colC] at hij ⊢
      · push Not at hdeg4
        have hdeg3 : ∀ v : V, (univ.filter (G.Adj v)).card = 3 := fun v => by
          have := hlow v; have := hdeg4 v; omega
        have heven : 2 ∣ n := by
          have hsum := G.sum_degrees_eq_twice_card_edges
          have hdeg_eq : ∀ v : V, G.degree v = 3 := fun v => by
            rw [← card_neighborFinset_eq_degree]
            convert hdeg3 v using 2
            ext x; simp [mem_neighborFinset]
          simp only [hdeg_eq, sum_const, card_univ, smul_eq_mul, hcard] at hsum
          have hdiv : 2 ∣ n * 3 := ⟨G.edgeFinset.card, hsum⟩
          exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv
        obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let N := univ.filter (G.Adj v)
        let R := (univ.erase v) \ N
        have hN3 : N.card = 3 := hdeg3 v
        have hNsub : N ⊆ univ.erase v := fun x hx =>
          mem_erase.mpr ⟨G.ne_of_adj (mem_filter.mp hx).2.symm, mem_univ _⟩
        have hRcard : R.card + 4 = n := by
          have h1 : R.card = (univ.erase v).card - N.card := card_sdiff_of_subset hNsub
          have h2 : (univ.erase v).card = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, hcard]
          have h3 : N.card ≤ (univ.erase v).card := card_le_card hNsub
          omega
        by_cases h2R : TwoColorableOn G R
        · exact threeColorable_of_twoColorable_rest htf v h2R
        · have hR6 : R.card = 6 := by
            by_contra hne
            have hle4 : R.card ≤ 4 := by obtain ⟨m, hm⟩ := heven; omega
            exact h2R (twoColorableOn_of_card_le_four htf R.card hle4 R rfl)
          obtain ⟨C, hCR, r, hr⟩ := exists_fiveCycle_subset_of_card_six htf hR6 h2R
          have hRC1 : (R \ C).card = 1 := by rw [card_sdiff_of_subset hCR, hR6, hr.2.2.1]
          obtain ⟨w, hwRC⟩ := card_eq_one.mp hRC1
          have hwR : w ∈ R := (mem_sdiff.mp (hwRC ▸ mem_singleton_self w)).1
          have hwC : w ∉ C := (mem_sdiff.mp (hwRC ▸ mem_singleton_self w)).2
          have hdisj_vN : v ∉ N := fun h => G.loopless.irrefl v (mem_filter.mp h).2
          have hdisj_vR : v ∉ R := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
          have hdisj_NR : ∀ x ∈ N, x ∉ R := fun x hx hR => (mem_sdiff.mp hR).2 hx
          have hwN : w ∉ N := fun h => hdisj_NR w h hwR
          have hwv : w ≠ v := fun h => hdisj_vR (h ▸ hwR)
          let M := insert w N
          have hMdisjC : Disjoint M C := disjoint_left.mpr fun x hxM hxC => by
            rcases mem_insert.mp hxM with rfl | hxN
            · exact hwC hxC
            · exact hdisj_NR x hxN (hCR hxC)
          have hpart : ∀ x : V, x = v ∨ x ∈ M ∨ x ∈ C := fun x => by
            by_cases hvx : x = v
            · left; exact hvx
            · by_cases hxN : x ∈ N
              · right; left; exact mem_insert_of_mem hxN
              · have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx, mem_univ _⟩, hxN⟩
                by_cases hxC : x ∈ C
                · right; right; exact hxC
                · right; left
                  have hxw : x ∈ ({w} : Finset V) := hwRC ▸ mem_sdiff.mpr ⟨hxR, hxC⟩
                  rw [mem_singleton.mp hxw]; exact mem_insert_self _ _
          have hC_deg_in_C : ∀ c ∈ C, (C.filter (G.Adj c)).card = 2 := by
            intro c hc
            obtain ⟨i, rfl⟩ := (isFiveCycle_mem_iff hr).mp hc
            have heq : C.filter (G.Adj (r i)) = {r (i + 1), r (i - 1)} := by
              ext y; simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hyC, hadj⟩
                obtain ⟨j, rfl⟩ := (isFiveCycle_mem_iff hr).mp hyC
                rcases (hr.2.2.2 i j).mp hadj with h | h
                · left; rw [h]
                · right; congr 1; exact eq_sub_of_add_eq h
              · rintro (rfl | rfl)
                · exact ⟨hr.2.1 _, (hr.2.2.2 _ _).mpr (Or.inl rfl)⟩
                · exact ⟨hr.2.1 _, (hr.2.2.2 _ _).mpr (Or.inr (sub_add_cancel i 1))⟩
            rw [heq, card_pair (fun h => by have hi := hr.1 h; fin_cases i <;> revert hi <;> decide)]
          have hC_deg_M : ∀ c ∈ C, (M.filter (G.Adj c)).card = 1 := by
            intro c hc
            have hcv : ¬ G.Adj c v := fun h => hdisj_NR c (mem_filter.mpr ⟨mem_univ _, h.symm⟩) (hCR hc)
            have hsplit : univ.filter (G.Adj c) = C.filter (G.Adj c) ∪ M.filter (G.Adj c) := by
              ext x; simp only [mem_filter, mem_univ, true_and, mem_union]
              constructor
              · intro hcx
                rcases hpart x with rfl | hxM | hxC
                · exact (hcv hcx).elim
                · right; exact ⟨hxM, hcx⟩
                · left; exact ⟨hxC, hcx⟩
              · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            have hdisj : Disjoint (C.filter (G.Adj c)) (M.filter (G.Adj c)) :=
              hMdisjC.symm.mono (filter_subset _ _) (filter_subset _ _)
            have hc3 := hdeg3 c
            rw [hsplit, card_union_of_disjoint hdisj, hC_deg_in_C c hc] at hc3
            omega
          have hdbl : (C.filter (G.Adj w)).card + ∑ u ∈ N, (C.filter (G.Adj u)).card = 5 := by
            have h1 : ∑ x ∈ M, (C.filter (G.Adj x)).card = ∑ c ∈ C, (M.filter (G.Adj c)).card := by
              simp only [card_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
              simp [adj_comm]
            rw [sum_insert hwN] at h1
            rw [h1, sum_congr rfl (fun c hc => hC_deg_M c hc), sum_const, smul_eq_mul, hr.2.2.1]
          have hw_deg : (C.filter (G.Adj w)).card + (N.filter (G.Adj w)).card = 3 := by
            have hwv' : ¬ G.Adj w v := fun h => hwN (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
            have hsplit : univ.filter (G.Adj w) = C.filter (G.Adj w) ∪ N.filter (G.Adj w) := by
              ext x; simp only [mem_filter, mem_univ, true_and, mem_union]
              constructor
              · intro hwx
                rcases hpart x with rfl | hxM | hxC
                · exact (hwv' hwx).elim
                · rcases mem_insert.mp hxM with rfl | hxN
                  · exact False.elim (G.loopless.irrefl _ hwx)
                  · right; exact ⟨hxN, hwx⟩
                · left; exact ⟨hxC, hwx⟩
              · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            have hdisj : Disjoint (C.filter (G.Adj w)) (N.filter (G.Adj w)) :=
              disjoint_left.mpr fun x hx1 hx2 =>
                hdisj_NR x (mem_filter.mp hx2).1 (hCR (mem_filter.mp hx1).1)
            have h3 := hdeg3 w
            rw [hsplit, card_union_of_disjoint hdisj] at h3
            exact h3
          have hu_deg : ∀ u ∈ N, (C.filter (G.Adj u)).card + (if G.Adj w u then 1 else 0) = 2 := by
            intro u hu
            have huv : G.Adj u v := (mem_filter.mp hu).2.symm
            have hsplit : (univ.filter (G.Adj u)).erase v =
                C.filter (G.Adj u) ∪ (if G.Adj w u then {w} else ∅) := by
              ext x; simp only [mem_erase, mem_filter, mem_univ, true_and, mem_union]
              constructor
              · rintro ⟨hxv, hux⟩
                rcases hpart x with rfl | hxM | hxC
                · exact (hxv rfl).elim
                · rcases mem_insert.mp hxM with rfl | hxN
                  · right; simp [hux.symm]
                  · exact (htf v u x huv.symm hux (mem_filter.mp hxN).2.symm).elim
                · left; exact ⟨hxC, hux⟩
              · rintro (⟨hxC, hux⟩ | hwx)
                · exact ⟨fun h => hdisj_vR (h ▸ hCR hxC), hux⟩
                · split_ifs at hwx with h
                  · rw [mem_singleton.mp hwx]; exact ⟨hwv, h.symm⟩
                  · simp at hwx
            have hdisj : Disjoint (C.filter (G.Adj u)) (if G.Adj w u then {w} else ∅) := by
              split_ifs
              · exact disjoint_singleton_right.mpr (fun h => hwC (mem_filter.mp h).1)
              · exact disjoint_empty_right _
            have h2 : ((univ.filter (G.Adj u)).erase v).card = 2 := by
              rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, huv⟩), hdeg3 u]
            rw [hsplit, card_union_of_disjoint hdisj] at h2
            split_ifs at h2 ⊢ <;> simp_all
          have hN_sum : (∑ u ∈ N, (C.filter (G.Adj u)).card) + (N.filter (G.Adj w)).card = 6 := by
            have h := Finset.sum_congr rfl (fun u hu => hu_deg u hu)
            rw [Finset.sum_add_distrib, sum_const, smul_eq_mul, hN3, ← Finset.card_filter] at h
            omega
          have hwC1 : (C.filter (G.Adj w)).card = 1 := by omega
          have hwN2 : (N.filter (G.Adj w)).card = 2 := by omega
          obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hwC1
          have hc0_mem : c0 ∈ C ∧ G.Adj w c0 := mem_filter.mp (hc0eq ▸ mem_singleton_self c0)
          obtain ⟨i0, rfl⟩ := (isFiveCycle_mem_iff hr).mp hc0_mem.1
          let s : Fin 5 → V := fun i => r (i0 + i)
          have hs : IsFiveCycle G C s := isFiveCycle_shift hr i0
          have hws0 : G.Adj w (s 0) := by simpa [s] using hc0_mem.2
          have hws_only : ∀ i : Fin 5, G.Adj w (s i) → i = 0 := by
            intro i hi
            have hm : s i ∈ ({s 0} : Finset V) := by
              have hmem : s i ∈ C.filter (G.Adj w) := mem_filter.mpr ⟨hs.2.1 i, hi⟩
              rw [hc0eq] at hmem
              simpa [s] using hmem
            exact hs.1 (mem_singleton.mp hm)
          have hN_no_s0 : ∀ u ∈ N, ¬ G.Adj u (s 0) := by
            intro u hu hus0
            have h1 := hC_deg_M (s 0) (hs.2.1 0)
            have hwM : w ∈ M.filter (G.Adj (s 0)) := mem_filter.mpr ⟨mem_insert_self _ _, hws0.symm⟩
            have huM : u ∈ M.filter (G.Adj (s 0)) := mem_filter.mpr ⟨mem_insert_of_mem hu, hus0.symm⟩
            have := Finset.card_le_one.mp h1.le _ huM _ hwM
            exact hwN (this ▸ hu)
          have hu3_ex : (N \ N.filter (G.Adj w)).card = 1 := by
            rw [card_sdiff_of_subset (filter_subset _ _), hN3, hwN2]
          obtain ⟨u3, hu3eq⟩ := card_eq_one.mp hu3_ex
          have hu3N : u3 ∈ N := (mem_sdiff.mp (hu3eq ▸ mem_singleton_self u3)).1
          have hu3nw : ¬ G.Adj w u3 := fun h =>
            (mem_sdiff.mp (hu3eq ▸ mem_singleton_self u3)).2 (mem_filter.mpr ⟨hu3N, h⟩)
          have hu3_deg2 : (C.filter (G.Adj u3)).card = 2 := by
            have := hu_deg u3 hu3N; simp [hu3nw] at this; exact this
          have hu_other_deg1 : ∀ u ∈ N, u ≠ u3 → (C.filter (G.Adj u)).card = 1 := by
            intro u hu hne
            have hwu : G.Adj w u := by
              by_contra hnw
              have hm : u ∈ ({u3} : Finset V) := hu3eq ▸ mem_sdiff.mpr ⟨hu, fun h => hnw (mem_filter.mp h).2⟩
              exact hne (mem_singleton.mp hm)
            have := hu_deg u hu; simp [hwu] at this; exact this
          have hu3_pair : (G.Adj u3 (s 1) ∧ G.Adj u3 (s 3)) ∨
              (G.Adj u3 (s 2) ∧ G.Adj u3 (s 4)) ∨ (G.Adj u3 (s 1) ∧ G.Adj u3 (s 4)) := by
            obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hu3_deg2
            have ha0 : a ∈ C.filter (G.Adj u3) := by rw [heq]; simp
            have hb0 : b ∈ C.filter (G.Adj u3) := by rw [heq]; simp
            have ha := mem_filter.mp ha0
            have hb := mem_filter.mp hb0
            obtain ⟨ia, rfl⟩ := (isFiveCycle_mem_iff hs).mp ha.1
            obtain ⟨ib, rfl⟩ := (isFiveCycle_mem_iff hs).mp hb.1
            have hia0 : ia ≠ 0 := fun h => hN_no_s0 u3 hu3N (h ▸ ha.2)
            have hib0 : ib ≠ 0 := fun h => hN_no_s0 u3 hu3N (h ▸ hb.2)
            have hiab : ia ≠ ib := fun h => hab (congrArg s h)
            have hnad : ¬ (ia + 1 = ib ∨ ib + 1 = ia) := fun h =>
              htf u3 (s ia) (s ib) ha.2 ((hs.2.2.2 ia ib).mpr h) hb.2.symm
            fin_cases ia <;> fin_cases ib
            all_goals
              first
              | exact (hia0 rfl).elim
              | exact (hib0 rfl).elim
              | exact (hiab rfl).elim
              | exact (hnad (by decide)).elim
              | exact Or.inl ⟨ha.2, hb.2⟩
              | exact Or.inl ⟨hb.2, ha.2⟩
              | exact Or.inr (Or.inl ⟨ha.2, hb.2⟩)
              | exact Or.inr (Or.inl ⟨hb.2, ha.2⟩)
              | exact Or.inr (Or.inr ⟨ha.2, hb.2⟩)
              | exact Or.inr (Or.inr ⟨hb.2, ha.2⟩)
          let colC : Fin 5 → Fin 3 :=
            if G.Adj u3 (s 1) ∧ G.Adj u3 (s 3) then ![0, 1, 0, 1, 2]
            else if G.Adj u3 (s 2) ∧ G.Adj u3 (s 4) then ![0, 2, 1, 0, 1]
            else ![1, 0, 1, 2, 0]
          have hcolC_proper : ∀ i j : Fin 5, (i + 1 = j ∨ j + 1 = i) → colC i ≠ colC j := by
            intro i j hij
            dsimp only [colC]
            split_ifs <;> (fin_cases i <;> fin_cases j <;> simp at hij ⊢)
          have hcolC0 : colC 0 ≠ 2 := by
            dsimp only [colC]; split_ifs <;> decide
          have hN_no_both : ∀ u ∈ N, ¬ ((∃ i : Fin 5, G.Adj u (s i) ∧ colC i = 0) ∧
              (∃ j : Fin 5, G.Adj u (s j) ∧ colC j = 1)) := by
            intro u hu ⟨⟨i, hui, hci⟩, ⟨j, huj, hcj⟩⟩
            by_cases hu3 : u = u3
            · subst u
              have hij_ne : i ≠ j := fun h => by subst h; rw [hci] at hcj; exact absurd hcj (by decide)
              have hu3_only : ∀ t : Fin 5, G.Adj u3 (s t) →
                  (t = i ∨ t = j) := by
                intro t hut
                have hsub : ({s i, s j} : Finset V) ⊆ C.filter (G.Adj u3) := by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact mem_filter.mpr ⟨hs.2.1 i, hui⟩
                  · exact mem_filter.mpr ⟨hs.2.1 j, huj⟩
                have heq : ({s i, s j} : Finset V) = C.filter (G.Adj u3) :=
                  eq_of_subset_of_card_le hsub (by rw [hu3_deg2, card_pair (fun h => hij_ne (hs.1 h))])
                have hm : s t ∈ ({s i, s j} : Finset V) := heq ▸ mem_filter.mpr ⟨hs.2.1 t, hut⟩
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with h | h
                · left; exact hs.1 h
                · right; exact hs.1 h
              by_cases h13 : G.Adj u3 (s 1) ∧ G.Adj u3 (s 3)
              · have h1 := hu3_only 1 h13.1
                have h3 := hu3_only 3 h13.2
                have hcol : colC = ![0, 1, 0, 1, 2] := by simp [colC, h13]
                rw [hcol] at hci hcj
                rcases h1 with h1' | h1' <;> rcases h3 with h3' | h3'
                · exact absurd (h1'.trans h3'.symm) (by decide)
                · rw [← h1'] at hci; exact absurd hci (by decide)
                · rw [← h3'] at hci; exact absurd hci (by decide)
                · exact absurd (h1'.trans h3'.symm) (by decide)
              · by_cases h24 : G.Adj u3 (s 2) ∧ G.Adj u3 (s 4)
                · have h2 := hu3_only 2 h24.1
                  have h4 := hu3_only 4 h24.2
                  have hcol : colC = ![0, 2, 1, 0, 1] := by simp [colC, h13, h24]
                  rw [hcol] at hci hcj
                  rcases h2 with h2' | h2' <;> rcases h4 with h4' | h4'
                  · exact absurd (h2'.trans h4'.symm) (by decide)
                  · rw [← h2'] at hci; exact absurd hci (by decide)
                  · rw [← h4'] at hci; exact absurd hci (by decide)
                  · exact absurd (h2'.trans h4'.symm) (by decide)
                · have h14 : G.Adj u3 (s 1) ∧ G.Adj u3 (s 4) := by
                    rcases hu3_pair with h | h | h
                    · exact (h13 h).elim
                    · exact (h24 h).elim
                    · exact h
                  have h1 := hu3_only 1 h14.1
                  have h4 := hu3_only 4 h14.2
                  have hcol : colC = ![1, 0, 1, 2, 0] := by simp [colC, h13, h24]
                  rw [hcol] at hci hcj
                  rcases h1 with h1' | h1' <;> rcases h4 with h4' | h4'
                  · exact absurd (h1'.trans h4'.symm) (by decide)
                  · rw [← h4'] at hcj; exact absurd hcj (by decide)
                  · rw [← h1'] at hcj; exact absurd hcj (by decide)
                  · exact absurd (h1'.trans h4'.symm) (by decide)
            · have h1 := hu_other_deg1 u hu hu3
              have hsi := mem_filter.mpr ⟨hs.2.1 i, hui⟩
              have hsj := mem_filter.mpr ⟨hs.2.1 j, huj⟩
              have hij := hs.1 (Finset.card_le_one.mp h1.le _ hsi _ hsj)
              subst hij; rw [hci] at hcj; exact absurd hcj (by decide)
          have hchoose : ∀ (i : Fin 5) (h : s i ∈ C), ((isFiveCycle_mem_iff hs).mp h).choose = i :=
            fun i h => hs.1 ((isFiveCycle_mem_iff hs).mp h).choose_spec
          refine ⟨fun x =>
            if x = v ∨ x = w then 2
            else if x ∈ N then if (∃ i : Fin 5, G.Adj x (s i) ∧ colC i = 0) then 1 else 0
            else if hC : x ∈ C then colC ((isFiveCycle_mem_iff hs).mp hC).choose
            else 0, ?_⟩
          have hpart4 : ∀ x : V, x = v ∨ x = w ∨ x ∈ N ∨ x ∈ C := fun x => by
            rcases hpart x with h | hM | hC
            · exact Or.inl h
            · rcases mem_insert.mp hM with rfl | hxN
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl hxN))
            · exact Or.inr (Or.inr (Or.inr hC))
          intro x y hxy
          rcases hpart4 x with rfl | rfl | hxN | hxC <;> rcases hpart4 y with rfl | rfl | hyN | hyC
          · exact (G.loopless.irrefl _ hxy).elim
          · exact (hwN (mem_filter.mpr ⟨mem_univ _, hxy⟩)).elim
          · have hyv : ¬ (y = x ∨ y = w) := by
              rintro (rfl | rfl); exact G.loopless.irrefl _ hxy; exact hwN hyN
            simp only [true_or, ↓reduceIte, hyv, hyN]; split_ifs <;> decide
          · exact (hdisj_NR y (mem_filter.mpr ⟨mem_univ _, hxy⟩) (hCR hyC)).elim
          · exact (hwN (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)).elim
          · exact (G.loopless.irrefl _ hxy).elim
          · have hyv : ¬ (y = v ∨ y = x) := by
              rintro (rfl | rfl); exact hdisj_vN hyN; exact hwN hyN
            simp only [or_true, ↓reduceIte, hyv, hyN]; split_ifs <;> decide
          · obtain ⟨j, rfl⟩ := (isFiveCycle_mem_iff hs).mp hyC
            have hj0 : j = 0 := hws_only j hxy
            subst hj0
            have hyv : ¬ (s 0 = v ∨ s 0 = x) := by
              rintro (h | h); exact hdisj_vR (h ▸ hCR hyC); exact hwC (h ▸ hyC)
            have hyN : s 0 ∉ N := fun h => hdisj_NR _ h (hCR hyC)
            simp only [or_true, ↓reduceIte, hyv, hyN, hyC, ↓reduceDIte, hchoose 0 hyC]
            exact hcolC0.symm
          · have hxv : ¬ (x = y ∨ x = w) := by
              rintro (rfl | rfl); exact G.loopless.irrefl _ hxy; exact hwN hxN
            simp only [true_or, ↓reduceIte, hxv, hxN]; split_ifs <;> decide
          · have hxv : ¬ (x = v ∨ x = y) := by
              rintro (rfl | rfl); exact hdisj_vN hxN; exact hwN hxN
            simp only [or_true, ↓reduceIte, hxv, hxN]; split_ifs <;> decide
          · exact (htf v x y (mem_filter.mp hxN).2 hxy (mem_filter.mp hyN).2.symm).elim
          · obtain ⟨j, rfl⟩ := (isFiveCycle_mem_iff hs).mp hyC
            have hxv : ¬ (x = v ∨ x = w) := by rintro (rfl | rfl); exact hdisj_vN hxN; exact hwN hxN
            have hyv : ¬ (s j = v ∨ s j = w) := by
              rintro (h | h); exact hdisj_vR (h ▸ hCR hyC); exact hwC (h ▸ hyC)
            have hyN : s j ∉ N := fun h => hdisj_NR _ h (hCR hyC)
            simp only [hxv, hxN, hyv, hyN, hyC, ↓reduceIte, ↓reduceDIte, hchoose j hyC]
            split_ifs with h0
            · intro heq; exact hN_no_both x hxN ⟨h0, ⟨j, hxy, heq.symm⟩⟩
            · intro heq; exact h0 ⟨j, hxy, heq.symm⟩
          · exact (hdisj_NR x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩) (hCR hxC)).elim
          · obtain ⟨i, rfl⟩ := (isFiveCycle_mem_iff hs).mp hxC
            have hi0 : i = 0 := hws_only i hxy.symm
            subst hi0
            have hxv : ¬ (s 0 = v ∨ s 0 = y) := by
              rintro (h | h); exact hdisj_vR (h ▸ hCR hxC); exact hwC (h ▸ hxC)
            have hxN : s 0 ∉ N := fun h => hdisj_NR _ h (hCR hxC)
            simp only [or_true, ↓reduceIte, hxv, hxN, hxC, ↓reduceDIte, hchoose 0 hxC]
            exact hcolC0
          · obtain ⟨i, rfl⟩ := (isFiveCycle_mem_iff hs).mp hxC
            have hxv : ¬ (s i = v ∨ s i = w) := by
              rintro (h | h); exact hdisj_vR (h ▸ hCR hxC); exact hwC (h ▸ hxC)
            have hxN : s i ∉ N := fun h => hdisj_NR _ h (hCR hxC)
            have hyv : ¬ (y = v ∨ y = w) := by rintro (rfl | rfl); exact hdisj_vN hyN; exact hwN hyN
            simp only [hxv, hxN, hxC, hyv, hyN, ↓reduceIte, ↓reduceDIte, hchoose i hxC]
            split_ifs with h0
            · intro heq; exact hN_no_both y hyN ⟨h0, ⟨i, hxy.symm, heq⟩⟩
            · intro heq; exact h0 ⟨i, hxy.symm, heq⟩
          · obtain ⟨i, rfl⟩ := (isFiveCycle_mem_iff hs).mp hxC
            obtain ⟨j, rfl⟩ := (isFiveCycle_mem_iff hs).mp hyC
            have hxv : ¬ (s i = v ∨ s i = w) := by
              rintro (h | h); exact hdisj_vR (h ▸ hCR hxC); exact hwC (h ▸ hxC)
            have hxN : s i ∉ N := fun h => hdisj_NR _ h (hCR hxC)
            have hyv : ¬ (s j = v ∨ s j = w) := by
              rintro (h | h); exact hdisj_vR (h ▸ hCR hyC); exact hwC (h ▸ hyC)
            have hyN : s j ∉ N := fun h => hdisj_NR _ h (hCR hyC)
            simp only [hxv, hxN, hxC, hyv, hyN, hyC, ↓reduceIte, ↓reduceDIte,
              hchoose i hxC, hchoose j hyC]
            exact hcolC_proper i j ((hs.2.2.2 i j).mp hxy)

end OpgMappingPlanar10

theorem OMA.solution : OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H1_R1.H1 := by
  intro V _ G hcard _ hgirth _
  classical
  have htf := OpgMappingPlanar10.triangleFree_of_four_le_egirth G hgirth
  obtain ⟨c, hc⟩ := OpgMappingPlanar10.threeColorable_of_card_le_ten
    (Fintype.card V) hcard V G rfl htf
  exact ⟨⟨c, fun h => by rw [SimpleGraph.cycleGraph_three_eq_top]; exact hc _ _ h⟩⟩
