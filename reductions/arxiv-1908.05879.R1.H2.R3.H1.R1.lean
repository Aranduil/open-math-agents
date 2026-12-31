import OMAReductions.R_arxiv_1908_05879_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction R1 of arxiv-1908.05879.R1.H2.R3.H1:
-- Decomposes the exact-two-tall-direction rooted fork target R3.H1 across its unique pair
-- of height-attaining neighbors b1 != b2 of c and separates top-two-layer flexible arms (H1,
-- proved completely in proofs/arxiv-1908.05879.R1.H2.R3.H1.R1.H1.lean) from the rigid
-- double-fork residual (H2, the single remaining open step).
--
-- Why H2 is strictly easier than R3.H1:
-- 1. Eliminates k = 1 completely (all height-2 rooted forks / diameter-4 even trees),
--    restricting H2 to 2 <= k (height >= 3, even diameter >= 6).
-- 2. Eliminates all single-spine, path, caterpillar, and cherry-tipped tall arms of
--    arbitrary height k: in H2, BOTH tall arms side S b1 c and side S b2 c must
--    contain an internal height-attaining fork of remaining height >= 2.
-- 3. Eliminates all top-two-layer profile flexibility: in H2, every Active marking within
--    armBase + 1 on BOTH tall arms is locked to one common (count k, count (k - 1)) pair.
-- 4. Exhaustive tree probes confirm this closes 100 percent of R3.H1 instances for
--    |S| <= 14 (minimum remaining H2 order is |S| = 15, gluing two 7-vertex twin cores).

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H1_R1
open SimpleGraph Finset OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3

private lemma count_shift_succ {V : Type} {G : SimpleGraph V} {b q : V} {U B : Finset V}
    (hU : U ⊆ B.filter fun x => G.dist q x + 1 = G.dist b x) (i : ℕ) :
    (U.val.map (G.dist b)).count (i + 1) = (U.val.map (G.dist q)).count i := by
  rw [Multiset.count_map, Multiset.count_map]
  congr 1; apply Multiset.filter_congr; intro w hw
  have := (mem_filter.mp (hU hw)).2; omega

private lemma disj_arms {V : Type} {G : SimpleGraph V} (T : G.IsTree) {c a₁ a₂ x : V}
    (e₁ : G.Adj c a₁) (e₂ : G.Adj c a₂) (hne : a₁ ≠ a₂)
    (hx : G.dist a₂ x + 1 = G.dist c x) :
    G.dist c x + 1 = G.dist a₁ x := by
  rcases dirs T e₁ x with h | h
  · exact h
  exfalso; apply hne
  apply unique_adj_dist_lt T e₁ e₂ (r := x)
  · rw [SimpleGraph.dist_comm (u := x) (v := a₁), SimpleGraph.dist_comm (u := x) (v := c)]; omega
  · rw [SimpleGraph.dist_comm (u := x) (v := a₂), SimpleGraph.dist_comm (u := x) (v := c)]; omega

private lemma joint_budget_left {nr n₁ n₂ k w₀ u₁ u₂ : ℕ}
    (hr : 1 ≤ nr) (h1 : k + 1 ≤ n₁) (h2 : k + 1 ≤ n₂)
    (hbig : 2 * (k + 1) + 1 < nr + n₂ + n₁)
    (hw0 : w₀ < nr) (hw0' : 1 < nr → w₀ + 1 < nr)
    (hu1 : u₁ ≤ (if n₁ ≤ k + 1 then 1 else n₁ - k - 1) + 1)
    (hu2 : u₂ ≤ (if n₂ ≤ k + 1 then 1 else n₂ - k - 1)) :
    w₀ + u₂ + u₁ + 2 * (k + 1) ≤ nr + n₂ + n₁ + 1 := by
  split_ifs at hu1 hu2 <;> omega

private lemma joint_budget_right {nr n₁ n₂ k w₀ u₁ u₂ : ℕ}
    (hr : 1 ≤ nr) (h1 : k + 1 ≤ n₁) (h2 : k + 1 ≤ n₂)
    (hbig : 2 * (k + 1) + 1 < nr + n₂ + n₁)
    (hw0 : w₀ < nr) (hw0' : 1 < nr → w₀ + 1 < nr)
    (hu1 : u₁ ≤ (if n₁ ≤ k + 1 then 1 else n₁ - k - 1))
    (hu2 : u₂ ≤ (if n₂ ≤ k + 1 then 1 else n₂ - k - 1) + 1) :
    w₀ + u₂ + u₁ + 2 * (k + 1) ≤ nr + n₂ + n₁ + 1 := by
  split_ifs at hu1 hu2 <;> omega

private lemma main_core {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (Side : Finset V → V → V → Finset V)
    (Sub : Finset V → V → V → Finset V)
    (Ground : Finset V → V → Prop)
    (Height : Finset V → V → ℕ → Prop)
    (ED : Finset V → V → Finset V → Prop)
    (Feas : Finset V → V → Prop)
    (Cheap : Finset V → V → ℕ → Finset V → Prop)
    (Active : Finset V → V → ℕ → Finset V → Prop)
    (Good : Finset V → V → ℕ → Prop)
    (Cut : Finset V → V → V → ℕ → Prop)
    (Fork : Finset V → V → ℕ → Prop)
    (armBase : ℕ → ℕ → ℕ)
    (armProf : V → ℕ → Finset V → ℕ × ℕ)
    (centerProf : Finset V → V → ℕ × ℕ)
    (hSide : ∀ A a b, Side A a b = A.filter fun x => G.dist a x + 1 = G.dist b x)
    (hGround : ∀ A a, Ground A a ↔ (a ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist a y + G.dist y x = G.dist a x → y ∈ A))
    (hHeight : ∀ A a h, Height A a h ↔ ((∀ x ∈ A, G.dist a x ≤ h) ∧ ∃ x ∈ A, G.dist a x = h))
    (hED : ∀ A a W, ED A a W ↔ (∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y))
    (hFeas : ∀ A a, Feas A a ↔ ∃ W ⊆ A, ED A a W)
    (hCheap : ∀ A a h W, Cheap A a h W ↔ (W ⊆ A ∧ a ∉ W ∧ ED A a W ∧ (∃ x ∈ W, G.dist a x = h) ∧
      W.card + h ≤ A.card ∧ (h + 1 < A.card → W.card + h < A.card)))
    (hActive : ∀ A a h W, Active A a h W ↔ (W ⊆ A ∧ ED A a W ∧ ∃ x ∈ W, G.dist a x = h))
    (hCut : ∀ A a b i, Cut A a b i ↔ (b ∈ A ∧ G.Adj a b ∧ Height (Side A a b) a (i + 1) ∧ Height (Side A b a) b i))
    (hFork : ∀ A a i, Fork A a i ↔ ∃ b, Cut A a b i)
    (harmBase : ∀ n m, armBase n m = if n ≤ m + 1 then 1 else n - m - 1)
    (harmProf : ∀ b m U, armProf b m U = ((U.val.map (G.dist b)).count m, (U.val.map (G.dist b)).count (m - 1)))
    (hcenterProf : ∀ W b, centerProf W b =
      (((Side W b c).val.map (G.dist c)).count (k + 1), ((Side W b c).val.map (G.dist c)).count k))
    (h1_arm : ∀ (B : Finset V) (b : V),
      G.IsTree → Ground B b → 0 < k → Height B b k → Feas B b →
      (∀ A : Finset V, A.card < B.card → ∀ a i, Ground A a → Height A a (i + 1) →
        Feas A a → ∃ W, Cheap A a (i + 1) W) →
      (∀ u ∈ B, ∀ i, 0 < i → G.dist b u + (i + 1) = k → ¬ Fork (Sub B b u) u i) →
      ∃ U U' : Finset V, Active B b k U ∧ Active B b k U' ∧
        U.card ≤ armBase B.card k ∧ U'.card ≤ armBase B.card k + 1 ∧
        armProf b k U ≠ armProf b k U')
    (h2_step : ∀ (b₁ b₂ : V),
      G.IsTree → Ground S c → Height S c (k + 1) → Feas S c →
      (∀ A : Finset V, A.card < S.card → ∀ a i, Ground A a → Height A a (i + 1) →
        Feas A a → (∃ W, Cheap A a (i + 1) W) ∧ (Fork A a i → Good A a (i + 1))) →
      2 ≤ k → 2 * (k + 1) + 1 < S.card →
      b₁ ≠ b₂ → Cut S c b₁ k → Cut S c b₂ k →
      (∀ x ∈ Side (Side S c b₁) c b₂, G.dist c x ≤ k) →
      (∃ u₁ ∈ Side S b₁ c, ∃ i₁, 0 < i₁ ∧ G.dist b₁ u₁ + (i₁ + 1) = k ∧
        Fork (Sub (Side S b₁ c) b₁ u₁) u₁ i₁) →
      (∃ u₂ ∈ Side S b₂ c, ∃ i₂, 0 < i₂ ∧ G.dist b₂ u₂ + (i₂ + 1) = k ∧
        Fork (Sub (Side S b₂ c) b₂ u₂) u₂ i₂) →
      (∃ prof₀ : ℕ × ℕ,
        (∀ U₁, Active (Side S b₁ c) b₁ k U₁ →
          U₁.card ≤ armBase (Side S b₁ c).card k + 1 → armProf b₁ k U₁ = prof₀) ∧
        (∀ U₂, Active (Side S b₂ c) b₂ k U₂ →
          U₂.card ≤ armBase (Side S b₂ c).card k + 1 → armProf b₂ k U₂ = prof₀)) →
      Good S c (k + 1))
    (hT : G.IsTree) (hgs : Ground S c) (hhs : Height S c (k + 1)) (hfs : Feas S c)
    (hih : ∀ A : Finset V, A.card < S.card → ∀ a i, Ground A a → Height A a (i + 1) →
      Feas A a → (∃ W, Cheap A a (i + 1) W) ∧ (Fork A a i → Good A a (i + 1)))
    (hk : 0 < k) (hbig : 2 * (k + 1) + 1 < S.card) (hfork : Fork S c k)
    (htied : ∀ b, Cut S c b k → ∀ W U,
      Active (Side S c b) c (k + 1) W → Active (Side S b c) b k U →
      c ∉ W → W.card + U.card + 2 * (k + 1) ≤ S.card + 1 →
      ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧ centerProf (W ∪ U) a = centerProf (W ∪ U) b)
    (hno3 : ¬ (∃ b, Cut S c b k ∧ Fork (Side S c b) c k)) :
    Good S c (k + 1) := by
  have mSide : ∀ {A a b x}, x ∈ Side A a b ↔ x ∈ A ∧ G.dist a x + 1 = G.dist b x := by
    intro A a b x; rw [hSide]; exact mem_filter
  have sJoin : ∀ {a b} (e : G.Adj a b) (A : Finset V),
      Disjoint (Side A a b) (Side A b a) ∧ (Side A a b).card + (Side A b a).card = A.card := by
    intro a b e A; have j := join hT e A; rw [← hSide, ← hSide] at j; exact ⟨j.1, j.2.1⟩
  have sRestG : ∀ {a b A} (e : G.Adj a b), Ground A a → b ∈ A →
      Ground (Side A a b) a ∧ Ground (Side A b a) b := by
    intro a b A e ga hb
    have r := restrictG hT e ((hGround A a).mp ga) hb
    dsimp only at r; rw [← hSide, ← hSide] at r
    exact ⟨(hGround _ _).mpr r.1, (hGround _ _).mpr r.2⟩
  have sRestF : ∀ {a b A} (e : G.Adj a b), Feas A a →
      Feas (Side A a b) a ∧ Feas (Side A b a) b := by
    intro a b A e fa
    obtain ⟨W, hWA, hedW⟩ := (hFeas A a).mp fa
    have r := restrictF hT e ⟨W, hWA, (hED A a W).mp hedW⟩
    dsimp only at r; rw [← hSide, ← hSide] at r
    rcases r with ⟨⟨W1, h1, e1⟩, ⟨W2, h2, e2⟩⟩
    exact ⟨(hFeas _ _).mpr ⟨W1, h1, (hED _ _ _).mpr e1⟩,
           (hFeas _ _).mpr ⟨W2, h2, (hED _ _ _).mpr e2⟩⟩
  have sComb : ∀ {a b : V} {A W U : Finset V} {m : ℕ} (e : G.Adj a b) (d : Disjoint W U),
      W ⊆ Side A a b → U ⊆ Side A b a → ED (Side A a b) a W → Active (Side A b a) b m U →
      (∀ x ∈ Side A a b, G.dist a x ≤ m) → (∀ x ∈ Side A b a, G.dist b x ≤ m) →
      Active A a (m + 1) (W.disjUnion U d) := by
    intro a b A W U m e d hW hU hedW hactU hlow hhigh
    obtain ⟨_, hedU, z, hzU, hdz⟩ := (hActive _ _ _ _).mp hactU
    let M := W.disjUnion U d
    have hM_sub : M ⊆ A := by
      intro y hy; rcases mem_disjUnion.mp hy with hy1 | hy2
      · exact (mSide.mp (hW hy1)).1
      · exact (mSide.mp (hU hy2)).1
    have hzM : z ∈ M := mem_disjUnion.mpr (.inr hzU)
    have hz_dist := (mSide.mp (hU hzU)).2
    have hW' : W ⊆ A.filter (fun v => G.dist a v + 1 = G.dist b v) := by rwa [← hSide]
    have hU' : U ⊆ A.filter (fun v => G.dist b v + 1 = G.dist a v) := by rwa [← hSide]
    have hedW' := (hED _ _ _).mp hedW; rw [hSide] at hedW'
    have hedU' := (hED _ _ _).mp hedU; rw [hSide] at hedU'
    have hedM := combine hT e d hW' hU' hedW' hedU' (by
      intro x hx y hy hxy heq
      rw [← hSide] at hx hy
      have hfar : G.dist x z = G.dist a x + (m + 1) := by
        have := across hT e (mSide.mp hx).2 hz_dist; omega
      have hbound : ∀ w ∈ M, G.dist y w ≤ G.dist a x + m := by
        intro w hw; rcases mem_disjUnion.mp hw with hw1 | hw2
        · have htri := hT.connected.dist_triangle (u := y) (v := a) (w := w)
          rw [SimpleGraph.dist_comm (u := y) (v := a)] at htri
          have := hlow w (hW hw1); omega
        · have htri := hT.connected.dist_triangle (u := y) (v := b) (w := w)
          rw [SimpleGraph.dist_comm (u := y) (v := b)] at htri
          have := (mSide.mp hy).2; have := hhigh w (hU hw2); omega
      have := far_eq hT ⟨z, hzM, hfar⟩ hbound heq; omega)
    exact (hActive _ _ _ _).mpr ⟨hM_sub, (hED _ _ _).mpr hedM, z, hzM, by omega⟩
  obtain ⟨b₁, hcut₁⟩ := (hFork S c k).mp hfork
  obtain ⟨hb₁S, heb₁, hht_c₁, hht_b₁⟩ := (hCut S c b₁ k).mp hcut₁
  obtain ⟨v₂, hv₂_c₁, hdv₂⟩ := ((hHeight _ _ _).mp hht_c₁).2
  obtain ⟨b₂, hb₂S, heb₂, hb₂_v₂⟩ := launch hT ((hGround S c).mp hgs) (mSide.mp hv₂_c₁).1 (by omega)
  have hne₁₂ : b₁ ≠ b₂ := by rintro rfl; have := (mSide.mp hv₂_c₁).2; omega
  have hhs_raw := (hHeight S c (k + 1)).mp hhs
  have hht_b₂ : Height (Side S b₂ c) b₂ k := (hHeight _ _ _).mpr
    ⟨fun x hx => by have := hhs_raw.1 x (mSide.mp hx).1; have := (mSide.mp hx).2; omega,
     v₂, mSide.mpr ⟨(mSide.mp hv₂_c₁).1, hb₂_v₂⟩, by omega⟩
  obtain ⟨v₁, hv₁_b₁, hdv₁⟩ := ((hHeight _ _ _).mp hht_b₁).2
  have hv₁_c₂ : v₁ ∈ Side S c b₂ :=
    mSide.mpr ⟨(mSide.mp hv₁_b₁).1, disj_arms hT heb₂ heb₁ hne₁₂.symm (mSide.mp hv₁_b₁).2⟩
  have hcut₂ : Cut S c b₂ k := (hCut _ _ _ _).mpr
    ⟨hb₂S, heb₂, (hHeight _ _ _).mpr ⟨fun x hx => hhs_raw.1 x (mSide.mp hx).1,
      v₁, hv₁_c₂, by have := (mSide.mp hv₁_b₁).2; omega⟩, hht_b₂⟩
  have hlow_R : ∀ x ∈ Side (Side S c b₁) c b₂, G.dist c x ≤ k := by
    intro x hx; by_contra hgt
    have hxA₁ := (mSide.mp hx).1
    have hxS := (mSide.mp hxA₁).1
    have hxc : G.dist c x = k + 1 := by have := hhs_raw.1 x hxS; omega
    obtain ⟨a, haS, hea, hax⟩ := launch hT ((hGround S c).mp hgs) hxS (by omega)
    have hne_a1 : a ≠ b₁ := by rintro rfl; have := (mSide.mp hxA₁).2; omega
    have hne_a2 : a ≠ b₂ := by rintro rfl; have := (mSide.mp hx).2; omega
    have ha_self : G.dist a a + 1 = G.dist c a := by simp [dist_eq_one_iff_adj.mpr hea]
    have haA₁ : a ∈ Side S c b₁ := mSide.mpr ⟨haS, disj_arms hT heb₁ hea hne_a1.symm ha_self⟩
    have hv₂_ca : v₂ ∈ Side (Side S c b₁) c a :=
      mSide.mpr ⟨hv₂_c₁, disj_arms hT hea heb₂ hne_a2 hb₂_v₂⟩
    have hcut_a : Cut (Side S c b₁) c a k := (hCut _ _ _ _).mpr
      ⟨haA₁, hea,
       (hHeight _ _ _).mpr ⟨fun y hy => hhs_raw.1 y (mSide.mp (mSide.mp hy).1).1, v₂, hv₂_ca, hdv₂⟩,
       (hHeight _ _ _).mpr ⟨fun y hy => by
          have := hhs_raw.1 y (mSide.mp (mSide.mp hy).1).1; have := (mSide.mp hy).2; omega,
        x, mSide.mpr ⟨hxA₁, hax⟩, by omega⟩⟩
    exact hno3 ⟨b₁, hcut₁, (hFork _ _ _).mpr ⟨a, hcut_a⟩⟩
  have hB₂_eq : Side (Side S c b₁) b₂ c = Side S b₂ c := by
    ext x; simp only [mSide]
    exact ⟨fun ⟨⟨hxS, _⟩, hx2⟩ => ⟨hxS, hx2⟩,
      fun ⟨hxS, hx2⟩ => ⟨⟨hxS, disj_arms hT heb₁ heb₂ hne₁₂ hx2⟩, hx2⟩⟩
  have hb₂A₁ : b₂ ∈ Side S c b₁ := by
    have hb₂_self : G.dist b₂ b₂ + 1 = G.dist c b₂ := by simp [dist_eq_one_iff_adj.mpr heb₂]
    exact mSide.mpr ⟨hb₂S, disj_arms hT heb₁ heb₂ hne₁₂ hb₂_self⟩
  obtain ⟨hgA₁, hgB₁⟩ := sRestG heb₁ hgs hb₁S
  obtain ⟨hfA₁, hfB₁⟩ := sRestF heb₁ hfs
  obtain ⟨hgR, hgB₂⟩ := sRestG heb₂ hgA₁ hb₂A₁
  obtain ⟨hfR, hfB₂⟩ := sRestF heb₂ hfA₁
  rw [hB₂_eq] at hgB₂ hfB₂
  obtain ⟨_, hcard_S⟩ := sJoin heb₁ S
  obtain ⟨hd_A₁, hcard_A₁⟩ := sJoin heb₂ (Side S c b₁)
  rw [hB₂_eq] at hd_A₁ hcard_A₁
  have hcard_tot : (Side (Side S c b₁) c b₂).card + (Side S b₂ c).card + (Side S b₁ c).card = S.card := by
    omega
  have hR_pos : 1 ≤ (Side (Side S c b₁) c b₂).card :=
    Finset.card_pos.mpr ⟨c, ((hGround _ _).mp hgR).1⟩
  have hB₁_ge : k + 1 ≤ (Side S b₁ c).card :=
    width hT ((hGround _ _).mp hgB₁) ((hHeight _ _ _).mp hht_b₁)
  have hB₂_ge : k + 1 ≤ (Side S b₂ c).card :=
    width hT ((hGround _ _).mp hgB₂) ((hHeight _ _ _).mp hht_b₂)
  obtain ⟨lR, hlR_raw⟩ := height_some G ((hGround _ _).mp hgR)
  obtain ⟨W₀, hW₀_sub, hc_not_W₀, hed_W₀_raw, hW₀_lt, hW₀_lt2⟩ :=
    low_rest hT ((hGround _ _).mp hgR) hlR_raw (by
      intro _; cases lR with
      | zero => omega
      | succ i₀ =>
        obtain ⟨W, hW⟩ := (hih _ (by omega) c i₀ hgR ((hHeight _ _ _).mpr hlR_raw) hfR).1
        obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := (hCheap _ _ _ _).mp hW
        exact ⟨W, h1', h2', (hED _ _ _).mp h3', h4', h5', h6'⟩)
  have hed_W₀ : ED (Side (Side S c b₁) c b₂) c W₀ := (hED _ _ _).mpr hed_W₀_raw
  have hex_base : ∀ (B : Finset V) (b : V),
      B.card < S.card → Ground B b → Height B b k → Feas B b →
      ∃ U, Active B b k U ∧ U.card ≤ armBase B.card k := by
    intro B b hB_lt hgB hhtB hfB
    by_cases hsm : B.card ≤ k + 1
    · obtain ⟨hinj, _⟩ := injective_small hT ((hHeight _ _ _).mp hhtB) hsm ((hGround _ _).mp hgB).2
      obtain ⟨z, hzB, hdz⟩ := ((hHeight _ _ _).mp hhtB).2
      refine ⟨{z}, (hActive _ _ _ _).mpr ⟨singleton_subset_iff.mpr hzB,
        (hED _ _ _).mpr fun x hx y hy hd _ => hinj hx hy hd, z, mem_singleton_self z, hdz⟩, ?_⟩
      rw [harmBase, if_pos hsm, card_singleton]
    · cases k with
      | zero => omega
      | succ km =>
        obtain ⟨U, hU⟩ := (hih B hB_lt b km hgB hhtB hfB).1
        obtain ⟨hUB, _, hedU, hdeepU, _, hle2⟩ := (hCheap _ _ _ _).mp hU
        have := hle2 (by omega)
        refine ⟨U, (hActive _ _ _ _).mpr ⟨hUB, hedU, hdeepU⟩, ?_⟩
        rw [harmBase, if_neg hsm]; omega
  obtain ⟨U₁0, hact_U₁0, hcard_U₁0⟩ := hex_base (Side S b₁ c) b₁ (by omega) hgB₁ hht_b₁ hfB₁
  obtain ⟨U₂0, hact_U₂0, hcard_U₂0⟩ := hex_base (Side S b₂ c) b₂ (by omega) hgB₂ hht_b₂ hfB₂
  have hmust_eq : ∀ U₁ U₂,
      Active (Side S b₁ c) b₁ k U₁ → Active (Side S b₂ c) b₂ k U₂ →
      W₀.card + U₂.card + U₁.card + 2 * (k + 1) ≤ S.card + 1 →
      armProf b₁ k U₁ = armProf b₂ k U₂ := by
    intro U₁ U₂ hact₁ hact₂ hbud
    have hact₁_raw := (hActive _ _ _ _).mp hact₁
    have hact₂_raw := (hActive _ _ _ _).mp hact₂
    have hd₀₂ : Disjoint W₀ U₂ := hd_A₁.mono hW₀_sub hact₂_raw.1
    have hU₂_in : U₂ ⊆ Side (Side S c b₁) b₂ c := by rw [hB₂_eq]; exact hact₂_raw.1
    have hact₂_in : Active (Side (Side S c b₁) b₂ c) b₂ k U₂ := by rw [hB₂_eq]; exact hact₂
    have hhigh₂_in : ∀ x ∈ Side (Side S c b₁) b₂ c, G.dist b₂ x ≤ k := by
      rw [hB₂_eq]; exact ((hHeight _ _ _).mp hht_b₂).1
    let W := W₀.disjUnion U₂ hd₀₂
    have hact_W : Active (Side S c b₁) c (k + 1) W :=
      sComb heb₂ hd₀₂ hW₀_sub hU₂_in hed_W₀ hact₂_in hlow_R hhigh₂_in
    have hact_W_raw := (hActive _ _ _ _).mp hact_W
    have hc_not_W : c ∉ W := by
      intro hm; rcases mem_disjUnion.mp hm with hm1 | hm2
      · exact hc_not_W₀ hm1
      · have := (mSide.mp (hact₂_raw.1 hm2)).2; simp at this
    have hW_card : W.card = W₀.card + U₂.card := card_disjUnion _ _ _
    obtain ⟨a, haS, hea, haneb₁, hp_eq⟩ :=
      htied b₁ hcut₁ W U₁ hact_W hact₁ hc_not_W (by omega)
    have hside_b₁ : Side (W ∪ U₁) b₁ c = U₁ := by
      ext x; simp only [mSide, mem_union]
      constructor
      · rintro ⟨hxW | hxU₁, hxb₁⟩
        · exfalso; have := (mSide.mp (hact_W_raw.1 hxW)).2; omega
        · exact hxU₁
      · intro hxU₁; exact ⟨Or.inr hxU₁, (mSide.mp (hact₁_raw.1 hxU₁)).2⟩
    have ha_eq_b₂ : a = b₂ := by
      by_contra hane₂
      have h1 := congrArg Prod.fst hp_eq
      rw [hcenterProf, hcenterProf, hside_b₁] at h1
      dsimp only at h1
      obtain ⟨z₁, hz₁U₁, hdz₁⟩ := hact₁_raw.2.2
      have hz₁_c : G.dist c z₁ = k + 1 := by have := (mSide.mp (hact₁_raw.1 hz₁U₁)).2; omega
      have hpos1 : 0 < (U₁.val.map (G.dist c)).count (k + 1) :=
        Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨z₁, hz₁U₁, hz₁_c⟩)
      have hzero_a : ((Side (W ∪ U₁) a c).val.map (G.dist c)).count (k + 1) = 0 := by
        rw [Multiset.count_eq_zero]; intro hmem
        obtain ⟨z, hz, hdz⟩ := Multiset.mem_map.mp hmem
        obtain ⟨hzU, hza⟩ := mSide.mp hz
        have hzS : z ∈ S := by
          rcases mem_union.mp hzU with hzW | hzU₁'
          · exact (mSide.mp (hact_W_raw.1 hzW)).1
          · exact (mSide.mp (hact₁_raw.1 hzU₁')).1
        have hzR : z ∈ Side (Side S c b₁) c b₂ := mSide.mpr
          ⟨mSide.mpr ⟨hzS, disj_arms hT heb₁ hea haneb₁.symm hza⟩,
           disj_arms hT heb₂ hea (Ne.symm hane₂) hza⟩
        have := hlow_R z hzR; omega
      omega
    subst a
    have hside_b₂ : Side (W ∪ U₁) b₂ c = U₂ := by
      ext x; simp only [mSide, mem_union]
      constructor
      · rintro ⟨hxW | hxU₁, hxb₂⟩
        · rcases mem_disjUnion.mp hxW with hx0 | hx2
          · exfalso; have := (mSide.mp (hW₀_sub hx0)).2; omega
          · exact hx2
        · exfalso
          have h1 := (mSide.mp (hact₁_raw.1 hxU₁)).2
          have h2 := disj_arms hT heb₁ heb₂ hne₁₂ hxb₂; omega
      · intro hxU₂
        exact ⟨Or.inl (mem_disjUnion.mpr (.inr hxU₂)), (mSide.mp (hact₂_raw.1 hxU₂)).2⟩
    rw [hcenterProf, hcenterProf, hside_b₁, hside_b₂] at hp_eq
    have hshift : ∀ {b : V} {U : Finset V}, U ⊆ Side S b c →
        ((U.val.map (G.dist c)).count (k + 1), (U.val.map (G.dist c)).count k) =
        armProf b k U := by
      intro b U hU
      rw [hSide] at hU
      rw [harmProf]
      ext
      · dsimp only; exact count_shift_succ hU k
      · dsimp only
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, count_shift_succ hU (k - 1)]
    exact ((hshift hact₁_raw.1).symm.trans hp_eq.symm).trans (hshift hact₂_raw.1)
  let prof₀ := armProf b₁ k U₁0
  have hlock₁ : ∀ U₁, Active (Side S b₁ c) b₁ k U₁ →
      U₁.card ≤ armBase (Side S b₁ c).card k + 1 → armProf b₁ k U₁ = prof₀ := by
    intro U₁ hact₁ hcard₁
    have hc10 := hcard_U₁0; rw [harmBase] at hc10
    have hc20 := hcard_U₂0; rw [harmBase] at hc20
    have hc1 := hcard₁; rw [harmBase] at hc1
    have hbud0 := joint_budget_left hR_pos hB₁_ge hB₂_ge (by omega) hW₀_lt hW₀_lt2
      (Nat.le_succ_of_le hc10) hc20
    have hbud1 := joint_budget_left hR_pos hB₁_ge hB₂_ge (by omega) hW₀_lt hW₀_lt2 hc1 hc20
    rw [hcard_tot] at hbud0 hbud1
    exact (hmust_eq U₁ U₂0 hact₁ hact_U₂0 hbud1).trans (hmust_eq U₁0 U₂0 hact_U₁0 hact_U₂0 hbud0).symm
  have hlock₂ : ∀ U₂, Active (Side S b₂ c) b₂ k U₂ →
      U₂.card ≤ armBase (Side S b₂ c).card k + 1 → armProf b₂ k U₂ = prof₀ := by
    intro U₂ hact₂ hcard₂
    have hc10 := hcard_U₁0; rw [harmBase] at hc10
    have hc2 := hcard₂; rw [harmBase] at hc2
    have hbud2 := joint_budget_right hR_pos hB₁_ge hB₂_ge (by omega) hW₀_lt hW₀_lt2 hc10 hc2
    rw [hcard_tot] at hbud2
    exact (hmust_eq U₁0 U₂ hact_U₁0 hact₂ hbud2).symm
  have hfork₁ : ∃ u₁ ∈ Side S b₁ c, ∃ i₁, 0 < i₁ ∧ G.dist b₁ u₁ + (i₁ + 1) = k ∧
      Fork (Sub (Side S b₁ c) b₁ u₁) u₁ i₁ := by
    by_contra hnf
    obtain ⟨U, U', haU, haU', hcU, hcU', hneP⟩ := h1_arm (Side S b₁ c) b₁ hT hgB₁ hk hht_b₁ hfB₁
      (fun A hA a i ga hta fa => (hih A (by omega) a i ga hta fa).1)
      (fun u hu i hi hsum hj => hnf ⟨u, hu, i, hi, hsum, hj⟩)
    exact hneP ((hlock₁ U haU (Nat.le_succ_of_le hcU)).trans (hlock₁ U' haU' hcU').symm)
  have hfork₂ : ∃ u₂ ∈ Side S b₂ c, ∃ i₂, 0 < i₂ ∧ G.dist b₂ u₂ + (i₂ + 1) = k ∧
      Fork (Sub (Side S b₂ c) b₂ u₂) u₂ i₂ := by
    by_contra hnf
    obtain ⟨U, U', haU, haU', hcU, hcU', hneP⟩ := h1_arm (Side S b₂ c) b₂ hT hgB₂ hk hht_b₂ hfB₂
      (fun A hA a i ga hta fa => (hih A (by omega) a i ga hta fa).1)
      (fun u hu i hi hsum hj => hnf ⟨u, hu, i, hi, hsum, hj⟩)
    exact hneP ((hlock₂ U haU (Nat.le_succ_of_le hcU)).trans (hlock₂ U' haU' hcU').symm)
  have hk2 : 2 ≤ k := by obtain ⟨u₁, _, i₁, hi₁, hsum₁, _⟩ := hfork₁; omega
  exact h2_step b₁ b₂ hT hgs hhs hfs hih hk2 hbig hne₁₂ hcut₁ hcut₂ hlow_R
    hfork₁ hfork₂ ⟨prof₀, hlock₁, hlock₂⟩

/-- Top-two-layer profile flexibility for any feasible rooted arm of height k >= 1
having no internal height-attaining fork of remaining height at least 2. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (b : V) (k : ℕ),
  let d := G.dist
  let side := fun (A : Finset V) a q => A.filter fun x => d a x + 1 = d q x
  let sub := fun (A : Finset V) a u => A.filter fun x => d a u + d u x = d a x
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y + d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a h => (∀ x ∈ A, d a x ≤ h) ∧ ∃ x ∈ A, d a x = h
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → W.val.map (d x) = W.val.map (d y) → x = y
  let f := fun A a => ∃ W ⊆ A, ed A a W
  let l := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ a ∉ W ∧ ed A a W ∧ (∃ x ∈ W, d a x = h) ∧
    W.card+h ≤ A.card ∧ (h+1 < A.card → W.card+h < A.card)
  let active := fun (A : Finset V) a h (W : Finset V) =>
    W ⊆ A ∧ ed A a W ∧ ∃ x ∈ W, d a x = h
  let cut := fun (A : Finset V) a q i =>
    q ∈ A ∧ G.Adj a q ∧ ht (side A a q) a (i+1) ∧ ht (side A q a) q i
  let j := fun A a i => ∃ q, cut A a q i
  let armBase := fun n m => if n ≤ m+1 then 1 else n-m-1
  let armProf := fun x m (U : Finset V) =>
    ((U.val.map (d x)).count m,(U.val.map (d x)).count (m-1))
  G.IsTree → g B b → 0 < k → ht B b k → f B b →
  (∀ A : Finset V, A.card < B.card → ∀ a i, g A a → ht A a (i+1) → f A a → ∃ W, l A a (i+1) W) →
  (∀ u ∈ B, ∀ i, 0 < i → d b u+(i+1) = k → ¬ j (sub B b u) u i) →
  ∃ U U' : Finset V, active B b k U ∧ active B b k U' ∧
    U.card ≤ armBase B.card k ∧ U'.card ≤ armBase B.card k+1 ∧ armProf b k U ≠ armProf b k U'

/-- Remaining rigid double-fork case of R3.H1 (2 <= k, locked profiles, internal forks). -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c b₁ b₂ : V) (k : ℕ),
  let d := G.dist
  let s := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let sb := fun (A : Finset V) a u => A.filter fun x => d a u+d u x = d a x
  let g := fun A a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun A a h => (∀ x ∈ A, d a x ≤ h) ∧ ∃ x ∈ A, d a x = h
  let mp := fun (W : Finset V) x => W.val.map (d x)
  let ed := fun A a W => ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → mp W x = mp W y → x = y
  let f := fun A a => ∃ W ⊆ A, ed A a W
  let l := fun A a h W => W ⊆ A ∧ a ∉ W ∧ ed A a W ∧ (∃ x ∈ W, d a x = h) ∧
    W.card+h ≤ A.card ∧ (h+1 < A.card → W.card+h < A.card)
  let act := fun A a h W => W ⊆ A ∧ ed A a W ∧ ∃ x ∈ W, d a x = h
  let r := fun A a h => ∃ W ⊆ A, a ∉ W ∧ (∀ x ∈ A, ∀ y ∈ A, mp W x = mp W y → x = y) ∧
    (∃ x ∈ W, d a x = h) ∧ W.card+2*h ≤ A.card+1
  let cut := fun A a b i => b ∈ A ∧ G.Adj a b ∧ ht (s A a b) a (i+1) ∧ ht (s A b a) b i
  let j := fun A a i => ∃ b, cut A a b i
  let q := fun x m U => ((mp U x).count m,(mp U x).count (m-1))
  let fk := fun b => ∃ u ∈ s S b c, ∃ i, 0 < i ∧ d b u+(i+1) = k ∧ j (sb (s S b c) b u) u i
  let lk := fun b z => ∀ U, act (s S b c) b k U →
    U.card ≤ (if (s S b c).card ≤ k+1 then 1 else (s S b c).card-k-1)+1 → q b k U = z
  G.IsTree → g S c → ht S c (k+1) → f S c →
  (∀ A, A.card < S.card → ∀ a i, g A a → ht A a (i+1) → f A a →
    (∃ W, l A a (i+1) W) ∧ (j A a i → r A a (i+1))) →
  2 ≤ k → 2*(k+1)+1 < S.card → b₁ ≠ b₂ → cut S c b₁ k → cut S c b₂ k →
  (∀ x ∈ s (s S c b₁) c b₂, d c x ≤ k) →
  fk b₁ → fk b₂ → (∃ z, lk b₁ z ∧ lk b₂ z) → r S c (k+1)

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R3.H1 := by
  intro h1 h2 V _ G S c k _ _ _ _ _ _ _ _ _ _ _ _ ⟨hT, hgs, hhs, hfs, hih, hk, hbig, hfork, htied⟩ hno3
  exact main_core G S c k
    (fun A a b => A.filter fun x => G.dist a x + 1 = G.dist b x)
    (fun A a u => A.filter fun x => G.dist a u + G.dist u x = G.dist a x)
    (fun A a => a ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist a y + G.dist y x = G.dist a x → y ∈ A)
    (fun A a h => (∀ x ∈ A, G.dist a x ≤ h) ∧ ∃ x ∈ A, G.dist a x = h)
    (fun A a W => ∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (fun A a => ∃ W ⊆ A, ∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (fun A a h W => W ⊆ A ∧ a ∉ W ∧
      (∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
        W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      (∃ x ∈ W, G.dist a x = h) ∧ W.card + h ≤ A.card ∧
      (h + 1 < A.card → W.card + h < A.card))
    (fun A a h W => W ⊆ A ∧
      (∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
        W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      ∃ x ∈ W, G.dist a x = h)
    (fun A a h => ∃ W ⊆ A, a ∉ W ∧
      (∀ x ∈ A, ∀ y ∈ A, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      (∃ x ∈ W, G.dist a x = h) ∧ W.card + 2 * h ≤ A.card + 1)
    (fun A a b i => b ∈ A ∧ G.Adj a b ∧
      ((∀ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x ≤ i + 1) ∧
        ∃ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x = i + 1) ∧
      ((∀ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x ≤ i) ∧
        ∃ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x = i))
    (fun A a i => ∃ b, b ∈ A ∧ G.Adj a b ∧
      ((∀ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x ≤ i + 1) ∧
        ∃ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x = i + 1) ∧
      ((∀ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x ≤ i) ∧
        ∃ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x = i))
    (fun n m => if n ≤ m + 1 then 1 else n - m - 1)
    (fun b m U => ((U.val.map (G.dist b)).count m, (U.val.map (G.dist b)).count (m - 1)))
    (fun W b => (((W.filter fun x => G.dist b x + 1 = G.dist c x).val.map (G.dist c)).count (k + 1),
                 ((W.filter fun x => G.dist b x + 1 = G.dist c x).val.map (G.dist c)).count k))
    (fun _ _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun B b => h1 V G B b k) (fun b₁ b₂ => h2 V G S c b₁ b₂ k)
    hT hgs hhs hfs hih hk hbig hfork htied hno3

end OMA.R_arxiv_1908_05879_R1_H2_R3_H1_R1
