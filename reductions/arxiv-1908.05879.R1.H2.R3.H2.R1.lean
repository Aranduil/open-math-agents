import OMAReductions.R_arxiv_1908_05879_R1_H2_R3

-- Credit: @bigdegenenergy
-- Sub-reduction R1 of arxiv-1908.05879.R1.H2.R3.H2.
-- Proves H1 completely (in proofs/arxiv-1908.05879.R1.H2.R3.H2.R1.H1.lean via h1_proof):
-- (1) Inactive tall branch peeling: if any ED-resolving set misses the deepest layer
--     of some tall branch, peeling that layer and applying strong IH lifts Good to S.
-- (2) Profile pigeonhole: using Tied and Good on S minus a tall branch, every tall branch
--     has strictly fewer achievable active top-two layer count pairs than tall branches.
-- (3) Height-2 closure (k = 1): under forced activity, an over-budget ED set has at most
--     one unmarked non-root vertex, forcing two all-marked P2 branches to collide.
-- Unconditionally lifts pure ED cardinality to full Good (Resolves + Active) in main
-- via forced activity on two distinct tall branches and depth_eq.
--
-- Why the single open step H2 is strictly easier than R3.H2:
-- - Conclusion drops both Resolves (cross-depth separation) and Active (deepest mark),
--   asking only for an ED-resolving set R subset S \ {c} with R.card + 2*(k+1) <= S.card + 1.
-- - Adds 2 <= k, forced activity of every tall branch in every ED-resolving set, and the
--   explicit strict profile-count upper bound on every tall branch.
-- - Exhaustive verification up to n = 16 shows H1 closes 545 of 564 (96.6 percent)
--   feasible R3.H2 trees, leaving only 19 trees (all with slack >= 2) in H2.

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
open SimpleGraph Finset OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3

-- Auxiliary tree-branch geometry lemmas

lemma other_branch_in_side {V : Type} {G : SimpleGraph V} (T : G.IsTree)
    {c b b' x : V} (eb : G.Adj c b) (eb' : G.Adj c b') (hne : b ≠ b')
    (hx : G.dist b' x + 1 = G.dist c x) :
    G.dist c x + 1 = G.dist b x := by
  have hcb' : G.dist c b' = 1 := dist_eq_one_iff_adj.mpr eb'
  have hcb : G.dist c b = 1 := dist_eq_one_iff_adj.mpr eb
  have hbb' : G.dist c b + 1 = G.dist b' b := by
    rcases dirs T eb' b with h | h
    · exact h
    · have hz : G.dist b' b = 0 := by omega
      exact False.elim (hne (T.connected.dist_eq_zero_iff.mp hz).symm)
  have hac := across T eb' hbb' hx
  omega

lemma branches_disjoint {V : Type} {G : SimpleGraph V} (T : G.IsTree)
    {c b b' : V} (S : Finset V) (eb : G.Adj c b) (eb' : G.Adj c b') (hne : b ≠ b') :
    Disjoint (S.filter fun x => G.dist b x + 1 = G.dist c x)
             (S.filter fun x => G.dist b' x + 1 = G.dist c x) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hx').2
  have h3 := other_branch_in_side T eb eb' hne h2
  omega

lemma branch_subset_other_side {V : Type} {G : SimpleGraph V} (T : G.IsTree)
    {c b b' : V} (S : Finset V) (eb : G.Adj c b) (eb' : G.Adj c b') (hne : b ≠ b') :
    (S.filter fun x => G.dist b' x + 1 = G.dist c x) ⊆
    (S.filter fun x => G.dist c x + 1 = G.dist b x) := by
  intro x hx
  obtain ⟨hxS, hxd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxS, other_branch_in_side T eb eb' hne hxd⟩

lemma three_tall_branches {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {c : V} {k : ℕ} (T : G.IsTree)
    (hg : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (hht : (∀ x ∈ S, G.dist c x ≤ k + 1) ∧ ∃ x ∈ S, G.dist c x = k + 1)
    (hMany : ∃ b,
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ k + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = k + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ k) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k)) ∧
      ∃ b',
        b' ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x) ∧ G.Adj c b' ∧
        ((∀ x ∈ (S.filter (fun x => G.dist c x + 1 = G.dist b x)).filter
            (fun x => G.dist c x + 1 = G.dist b' x), G.dist c x ≤ k + 1) ∧
          ∃ x ∈ (S.filter (fun x => G.dist c x + 1 = G.dist b x)).filter
            (fun x => G.dist c x + 1 = G.dist b' x), G.dist c x = k + 1) ∧
        ((∀ x ∈ (S.filter (fun x => G.dist c x + 1 = G.dist b x)).filter
            (fun x => G.dist b' x + 1 = G.dist c x), G.dist b' x ≤ k) ∧
          ∃ x ∈ (S.filter (fun x => G.dist c x + 1 = G.dist b x)).filter
            (fun x => G.dist b' x + 1 = G.dist c x), G.dist b' x = k)) :
    ∃ b₁ b₂ b₃ : V,
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      (b₁ ∈ S ∧ G.Adj c b₁ ∧ ∃ x ∈ S, G.dist b₁ x + 1 = G.dist c x ∧ G.dist b₁ x = k) ∧
      (b₂ ∈ S ∧ G.Adj c b₂ ∧ ∃ x ∈ S, G.dist b₂ x + 1 = G.dist c x ∧ G.dist b₂ x = k) ∧
      (b₃ ∈ S ∧ G.Adj c b₃ ∧ ∃ x ∈ S, G.dist b₃ x + 1 = G.dist c x ∧ G.dist b₃ x = k) := by
  obtain ⟨b₁, ⟨hb₁S, eb₁, _, _, x₁, hx₁, dx₁⟩, b₂, hb₂in, eb₂, ⟨_, x₃, hx₃, dx₃⟩, ⟨_, x₂, hx₂, dx₂⟩⟩ := hMany
  obtain ⟨hb₂S, hb₂side⟩ := Finset.mem_filter.mp hb₂in
  have h12 : b₁ ≠ b₂ := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hb₂side
    have := dist_eq_one_iff_adj.mpr eb₁
    omega
  obtain ⟨hx₁S, hx₁side⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨hx₂in, hx₂side⟩ := Finset.mem_filter.mp hx₂
  obtain ⟨hx₂S, _⟩ := Finset.mem_filter.mp hx₂in
  obtain ⟨hx₃in, hx₃side2⟩ := Finset.mem_filter.mp hx₃
  obtain ⟨hx₃S, hx₃side1⟩ := Finset.mem_filter.mp hx₃in
  obtain ⟨b₃, hb₃S, eb₃, hx₃side3⟩ := launch T hg hx₃S (by omega)
  have h13 : b₁ ≠ b₃ := by
    rintro rfl
    omega
  have h23 : b₂ ≠ b₃ := by
    rintro rfl
    omega
  exact ⟨b₁, b₂, b₃, h12, h13, h23,
    ⟨hb₁S, eb₁, x₁, hx₁S, hx₁side, dx₁⟩,
    ⟨hb₂S, eb₂, x₂, hx₂S, hx₂side, dx₂⟩,
    ⟨hb₃S, eb₃, x₃, hx₃S, hx₃side3, by omega⟩⟩

lemma two_other_tall {V : Type} [DecidableEq V] {b b₁ b₂ b₃ : V}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    ∃ u v : V, u ≠ v ∧ u ≠ b ∧ v ≠ b ∧ (u = b₁ ∨ u = b₂ ∨ u = b₃) ∧ (v = b₁ ∨ v = b₂ ∨ v = b₃) := by
  by_cases h1 : b = b₁
  · subst h1
    exact ⟨b₂, b₃, h23, h12.symm, h13.symm, .inr (.inl rfl), .inr (.inr rfl)⟩
  · by_cases h2 : b = b₂
    · subst h2
      exact ⟨b₁, b₃, h13, h12, h23.symm, .inl rfl, .inr (.inr rfl)⟩
    · exact ⟨b₁, b₂, h12, Ne.symm h1, Ne.symm h2, .inl rfl, .inr (.inl rfl)⟩

lemma leaf_dist_eq_parent_succ {V : Type} {G : SimpleGraph V} (T : G.IsTree)
    {S : Finset V} {c u z w : V} {k : ℕ}
    (hht : ∀ x ∈ S, G.dist c x ≤ k + 1)
    (hwS : w ∈ S) (huz : G.Adj u z) (hdu : G.dist c u = k) (hdz : G.dist c z = k + 1)
    (hnw : w ≠ z) :
    G.dist z w = G.dist u w + 1 := by
  rcases dirs T huz w with h | h
  · exact h.symm
  · exfalso
    have hcu : G.dist u c + 1 = G.dist z c := by
      rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := z)]
      omega
    have hac := across T huz hcu h
    have hcw := hht w hwS
    rw [SimpleGraph.dist_comm (u := u) (v := c)] at hac
    have hzw0 : G.dist z w = 0 := by omega
    exact hnw (T.connected.dist_eq_zero_iff.mp hzw0).symm

lemma leaf_map_succ {V : Type} {G : SimpleGraph V} (T : G.IsTree)
    {S W : Finset V} {c u z : V} {k : ℕ}
    (hht : ∀ x ∈ S, G.dist c x ≤ k + 1) (hWS : W ⊆ S)
    (huz : G.Adj u z) (hdu : G.dist c u = k) (hdz : G.dist c z = k + 1) (hzW : z ∉ W) :
    W.val.map (G.dist z) = (W.val.map (G.dist u)).map (· + 1) := by
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun w hw => ?_
  have hwW : w ∈ W := hw
  have hnw : w ≠ z := fun h => hzW (h ▸ hwW)
  exact leaf_dist_eq_parent_succ T hht (hWS hwW) huz hdu hdz hnw

lemma ed_erase_root {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S R : Finset V} {c : V}
    (hed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      R.val.map (G.dist x) = R.val.map (G.dist y) → x = y) :
    ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      (R.erase c).val.map (G.dist x) = (R.erase c).val.map (G.dist y) → x = y := by
  intro x hx y hy hxy heq
  by_cases hcR : c ∈ R
  · apply hed x hx y hy hxy
    have hcons : c ::ₘ (R.erase c).val = R.val := Multiset.cons_erase hcR
    rw [← hcons, Multiset.map_cons, Multiset.map_cons,
      SimpleGraph.dist_comm (u := x), SimpleGraph.dist_comm (u := y), hxy, heq]
  · rw [Finset.erase_eq_of_notMem hcR] at heq
    exact hed x hx y hy hxy heq

-- Sub-reduction steps H1 (proved in h1_proof) and H2 (single open step)

/-- Closed cases of R3.H2: height 2 (k = 1), existence of an ED-resolving set leaving
some tall branch inactive at depth k+1, or existence of a tall branch whose achievable
active top-two layer count pairs outnumber the other tall branches. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let side := fun (A : Finset V) a b => A.filter fun x => d a x + 1 = d b x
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
  let r := fun (A : Finset V) a h => ∃ W ⊆ A, a ∉ W ∧
    (∀ x ∈ A, ∀ y ∈ A, W.val.map (d x) = W.val.map (d y) → x = y) ∧
    (∃ x ∈ W, d a x = h) ∧ W.card+2*h ≤ A.card+1
  let cut := fun (A : Finset V) a b i =>
    b ∈ A ∧ G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i
  let j := fun A a i => ∃ b, cut A a b i
  let p := fun W b =>
    let m := (side W b c).val.map (d c)
    (m.count (k+1),m.count k)
  G.IsTree ∧ g S c ∧ ht S c (k+1) ∧ f S c ∧
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) → f A a →
    (∃ W, l A a (i+1) W) ∧ (j A a i → r A a (i+1))) ∧
  0 < k ∧ 2*(k+1)+1 < S.card ∧ j S c k ∧
  (∀ b, cut S c b k → ∀ W U, active (side S c b) c (k+1) W → active (side S b c) b k U →
    c ∉ W → W.card+U.card+2*(k+1) ≤ S.card+1 →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧ p (W ∪ U) a = p (W ∪ U) b) →
  (∃ b, cut S c b k ∧ j (side S c b) c k) →
  (k = 1 ∨
    (∃ b, cut S c b k ∧ ∃ R ⊆ S, ed S c R ∧ ∀ x ∈ R, d b x + 1 = d c x → d c x ≠ k + 1) ∨
    (∃ b, cut S c b k ∧ ∃ Q : Finset (ℕ × ℕ),
      (∀ q ∈ Q, ∃ U, active (side S b c) b k U ∧ p U b = q) ∧
      ∀ T : Finset V, (∀ a ∈ T, cut S c a k ∧ a ≠ b) → T.card < Q.card)) →
  r S c (k+1)

/-- Single open step: pure ED cardinality bound for height >= 3 (k >= 2) under forced
activity of every tall branch and strict profile-diversity upper bound on every tall branch.
No Resolves (cross-depth separation) and no Active witness are required. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let side := fun (A : Finset V) a b => A.filter fun x => d a x + 1 = d b x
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
  let r := fun (A : Finset V) a h => ∃ W ⊆ A, a ∉ W ∧
    (∀ x ∈ A, ∀ y ∈ A, W.val.map (d x) = W.val.map (d y) → x = y) ∧
    (∃ x ∈ W, d a x = h) ∧ W.card+2*h ≤ A.card+1
  let cut := fun (A : Finset V) a b i =>
    b ∈ A ∧ G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i
  let j := fun A a i => ∃ b, cut A a b i
  let p := fun W b =>
    let m := (side W b c).val.map (d c)
    (m.count (k+1),m.count k)
  G.IsTree ∧ g S c ∧ ht S c (k+1) ∧ f S c ∧
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) → f A a →
    (∃ W, l A a (i+1) W) ∧ (j A a i → r A a (i+1))) ∧
  2 ≤ k ∧ 2*(k+1)+1 < S.card ∧ j S c k ∧
  (∀ b, cut S c b k → ∀ W U, active (side S c b) c (k+1) W → active (side S b c) b k U →
    c ∉ W → W.card+U.card+2*(k+1) ≤ S.card+1 →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧ p (W ∪ U) a = p (W ∪ U) b) →
  (∃ b, cut S c b k ∧ j (side S c b) c k) →
  (∀ b, cut S c b k → ∀ R ⊆ S, ed S c R → ∃ x ∈ R, d b x + 1 = d c x ∧ d c x = k + 1) →
  (∀ b, cut S c b k → ∀ Q : Finset (ℕ × ℕ),
    (∀ q ∈ Q, ∃ U, active (side S b c) b k U ∧ p U b = q) →
    ∃ T : Finset V, (∀ a ∈ T, cut S c a k ∧ a ≠ b) ∧ Q.card ≤ T.card) →
  ∃ R ⊆ S, c ∉ R ∧ ed S c R ∧ R.card + 2*(k+1) ≤ S.card + 1

-- Unconditional lifting of ED to Good under two active tall branches

lemma lift_ed_to_good {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S R : Finset V} {c b₁ b₂ : V} {k : ℕ} (T : G.IsTree)
    (hht : ∀ x ∈ S, G.dist c x ≤ k + 1)
    (hRS : R ⊆ S) (hcR : c ∉ R)
    (hed : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      R.val.map (G.dist x) = R.val.map (G.dist y) → x = y)
    (hbud : R.card + 2 * (k + 1) ≤ S.card + 1)
    (eb₁ : G.Adj c b₁) (eb₂ : G.Adj c b₂) (hne : b₁ ≠ b₂)
    (ha₁ : ∃ a₁ ∈ R, G.dist b₁ a₁ + 1 = G.dist c a₁ ∧ G.dist c a₁ = k + 1)
    (ha₂ : ∃ a₂ ∈ R, G.dist b₂ a₂ + 1 = G.dist c a₂ ∧ G.dist c a₂ = k + 1) :
    ∃ W ⊆ S, c ∉ W ∧
      (∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      (∃ x ∈ W, G.dist c x = k + 1) ∧ W.card + 2 * (k + 1) ≤ S.card + 1 := by
  obtain ⟨a₁, ha₁R, ha₁side, ha₁d⟩ := ha₁
  obtain ⟨a₂, ha₂R, ha₂side, ha₂d⟩ := ha₂
  have hfar : ∀ x ∈ S, ∃ z ∈ R, G.dist x z = G.dist c x + (k + 1) := by
    intro x hx
    rcases dirs T eb₁ x with hx1 | hx1
    · refine ⟨a₁, ha₁R, ?_⟩
      rw [across T eb₁ hx1 ha₁side]
      omega
    · have hx2 := other_branch_in_side T eb₂ eb₁ hne.symm hx1
      refine ⟨a₂, ha₂R, ?_⟩
      rw [across T eb₂ hx2 ha₂side]
      omega
  refine ⟨R, hRS, hcR, ?_, ⟨a₁, ha₁R, ha₁d⟩, hbud⟩
  intro x hx y hy heq
  have hdeq : G.dist c x = G.dist c y :=
    depth_eq T (fun w hw => hht w (hRS hw)) (hfar x hx) (hfar y hy) heq
  exact hed x hx y hy hdeq heq

-- Complete proof of H1

lemma h1_inactive_peel {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {c : V} {k : ℕ}
    (T : G.IsTree)
    (hg : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (hht : (∀ x ∈ S, G.dist c x ≤ k + 1) ∧ ∃ x ∈ S, G.dist c x = k + 1)
    (hih : ∀ A : Finset V, A.card < S.card → ∀ a i,
      (a ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist a y + G.dist y x = G.dist a x → y ∈ A) →
      ((∀ x ∈ A, G.dist a x ≤ i + 1) ∧ ∃ x ∈ A, G.dist a x = i + 1) →
      (∃ W ⊆ A, ∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
        W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) →
      (∃ W, W ⊆ A ∧ a ∉ W ∧
        (∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
          W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
        (∃ x ∈ W, G.dist a x = i + 1) ∧
        W.card + (i + 1) ≤ A.card ∧ (i + 1 + 1 < A.card → W.card + (i + 1) < A.card)) ∧
      ((∃ b, b ∈ A ∧ G.Adj a b ∧
        ((∀ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x ≤ i + 1) ∧
          ∃ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x = i + 1) ∧
        ((∀ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x ≤ i) ∧
          ∃ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x = i)) →
        ∃ W ⊆ A, a ∉ W ∧
          (∀ x ∈ A, ∀ y ∈ A, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
          (∃ x ∈ W, G.dist a x = i + 1) ∧ W.card + 2 * (i + 1) ≤ A.card + 1))
    (hkpos : 0 < k)
    (b₁ b₂ b₃ : V) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hb₁ : b₁ ∈ S ∧ G.Adj c b₁ ∧ ∃ x ∈ S, G.dist b₁ x + 1 = G.dist c x ∧ G.dist b₁ x = k)
    (hb₂ : b₂ ∈ S ∧ G.Adj c b₂ ∧ ∃ x ∈ S, G.dist b₂ x + 1 = G.dist c x ∧ G.dist b₂ x = k)
    (hb₃ : b₃ ∈ S ∧ G.Adj c b₃ ∧ ∃ x ∈ S, G.dist b₃ x + 1 = G.dist c x ∧ G.dist b₃ x = k)
    (b : V) (hbS : b ∈ S) (eb : G.Adj c b)
    (hbtall : ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k)
    (R : Finset V) (hRS : R ⊆ S)
    (hedR : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      R.val.map (G.dist x) = R.val.map (G.dist y) → x = y)
    (hinact : ∀ x ∈ R, G.dist b x + 1 = G.dist c x → G.dist c x ≠ k + 1) :
    ∃ W ⊆ S, c ∉ W ∧
      (∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      (∃ x ∈ W, G.dist c x = k + 1) ∧ W.card + 2 * (k + 1) ≤ S.card + 1 := by
  let Lb := S.filter fun x => G.dist b x + 1 = G.dist c x ∧ G.dist c x = k + 1
  let A := S \ Lb
  have hLb_sub : Lb ⊆ S := Finset.filter_subset _ _
  have hLb_ne : Lb.Nonempty := by
    obtain ⟨v, hv, dv⟩ := hbtall
    obtain ⟨hvS, hvside⟩ := Finset.mem_filter.mp hv
    exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hvside, by omega⟩⟩
  have hA_card : A.card < S.card := by
    have hs : A.card + Lb.card = S.card := Finset.card_sdiff_add_card_eq_card hLb_sub
    have hpos : 0 < Lb.card := Finset.card_pos.mpr hLb_ne
    omega
  have hA_sub : A ⊆ S := Finset.sdiff_subset
  have hA_g : c ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ A := by
    refine ⟨Finset.mem_sdiff.mpr ⟨hg.1, ?_⟩, ?_⟩
    · intro hcL
      have h0 := (Finset.mem_filter.mp hcL).2.2
      rw [SimpleGraph.dist_self] at h0
      omega
    · intro x hx y hy
      have hxS := hA_sub hx
      have hyS := hg.2 x hxS y hy
      refine Finset.mem_sdiff.mpr ⟨hyS, ?_⟩
      intro hyL
      have hdy := (Finset.mem_filter.mp hyL).2.2
      have hdx := hht.1 x hxS
      have hdyx : G.dist y x = 0 := by omega
      have hyx : y = x := T.connected.dist_eq_zero_iff.mp hdyx
      subst hyx
      exact (Finset.mem_sdiff.mp hx).2 hyL
  obtain ⟨u, v, huv, hub, hvb, hu_mem, hv_mem⟩ := two_other_tall (b := b) h12 h13 h23
  have get_info : ∀ z, (z = b₁ ∨ z = b₂ ∨ z = b₃) →
      z ∈ S ∧ G.Adj c z ∧ ∃ x ∈ S, G.dist z x + 1 = G.dist c x ∧ G.dist z x = k := by
    rintro z (rfl | rfl | rfl) <;> assumption
  obtain ⟨huS, eu, xu, hxuS, hxuside, hxud⟩ := get_info u hu_mem
  obtain ⟨hvS, ev, xv, hxvS, hxvside, hxvd⟩ := get_info v hv_mem
  have hnotLb_of_other : ∀ {z x : V}, G.Adj c z → z ≠ b →
      G.dist z x + 1 = G.dist c x → x ∉ Lb := by
    intro z x ez hzb hzx hxL
    have hxb := (Finset.mem_filter.mp hxL).2.1
    have hxb' := other_branch_in_side T eb ez hzb.symm hzx
    omega
  have huA : u ∈ A := Finset.mem_sdiff.mpr ⟨huS, hnotLb_of_other eu hub (center eu.symm)⟩
  have hxuA : xu ∈ A := Finset.mem_sdiff.mpr ⟨hxuS, hnotLb_of_other eu hub hxuside⟩
  have hxvA : xv ∈ A := Finset.mem_sdiff.mpr ⟨hxvS, hnotLb_of_other ev hvb hxvside⟩
  have hA_ht : (∀ x ∈ A, G.dist c x ≤ k + 1) ∧ ∃ x ∈ A, G.dist c x = k + 1 :=
    ⟨fun x hx => hht.1 x (hA_sub hx), xu, hxuA, by omega⟩
  have hA_f : ∃ W ⊆ A, ∀ x ∈ A, ∀ y ∈ A, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y := by
    refine ⟨R, ?_, fun x hx y hy => hedR x (hA_sub hx) y (hA_sub hy)⟩
    intro x hxR
    refine Finset.mem_sdiff.mpr ⟨hRS hxR, ?_⟩
    intro hxL
    obtain ⟨_, hxb, hxd⟩ := Finset.mem_filter.mp hxL
    exact hinact x hxR hxb hxd
  have hA_fork : ∃ b', b' ∈ A ∧ G.Adj c b' ∧
      ((∀ x ∈ A.filter (fun x => G.dist c x + 1 = G.dist b' x), G.dist c x ≤ k + 1) ∧
        ∃ x ∈ A.filter (fun x => G.dist c x + 1 = G.dist b' x), G.dist c x = k + 1) ∧
      ((∀ x ∈ A.filter (fun x => G.dist b' x + 1 = G.dist c x), G.dist b' x ≤ k) ∧
        ∃ x ∈ A.filter (fun x => G.dist b' x + 1 = G.dist c x), G.dist b' x = k) := by
    refine ⟨u, huA, eu, ⟨fun x hx => hA_ht.1 x (Finset.mem_filter.mp hx).1, xv, ?_, by omega⟩,
      ⟨fun x hx => ?_, xu, Finset.mem_filter.mpr ⟨hxuA, hxuside⟩, hxud⟩⟩
    · exact Finset.mem_filter.mpr ⟨hxvA, other_branch_in_side T eu ev huv hxvside⟩
    · obtain ⟨hxA, hxside⟩ := Finset.mem_filter.mp hx
      have := hA_ht.1 x hxA
      omega
  obtain ⟨W, hWA, hcW, hresA, ⟨a, haW, had⟩, hbudA⟩ := (hih A hA_card c k hA_g hA_ht hA_f).2 hA_fork
  clear hih hA_fork hA_f hA_ht hA_g get_info hnotLb_of_other hb₁ hb₂ hb₃
  have hWS : W ⊆ S := hWA.trans hA_sub
  refine ⟨W, hWS, hcW, ?_, ⟨a, haW, had⟩, by omega⟩
  have hstep_res : ∀ x ∈ S, ∀ y ∈ S, x ∈ Lb → W.val.map (G.dist x) = W.val.map (G.dist y) → x = y := by
    intro x hxS y hyS hxL heq
    obtain ⟨_, hxb, hxd⟩ := Finset.mem_filter.mp hxL
    have ha_not_b : G.dist c a + 1 = G.dist b a := by
      rcases dirs T eb a with h | h
      · exact h
      · exfalso
        have haA := hWA haW
        exact (Finset.mem_sdiff.mp haA).2 (Finset.mem_filter.mpr ⟨hA_sub haA, h, had⟩)
    have hxa : G.dist x a = 2 * (k + 1) := by
      rw [SimpleGraph.dist_comm, across T eb ha_not_b hxb]
      omega
    have h2mem : 2 * (k + 1) ∈ W.val.map (G.dist y) := by
      rw [← heq]
      exact Multiset.mem_map.mpr ⟨a, haW, hxa⟩
    obtain ⟨a', ha'W, hya'⟩ := Multiset.mem_map.mp h2mem
    have hdy : G.dist c y = k + 1 := by
      have htri := T.connected.dist_triangle (u := y) (v := c) (w := a')
      rw [SimpleGraph.dist_comm (u := y) (v := c)] at htri
      have hy_le := hht.1 y hyS
      have ha'_le := hht.1 a' (hWS ha'W)
      omega
    have hxW : x ∉ W := fun h => (Finset.mem_sdiff.mp (hWA h)).2 hxL
    have hyW : y ∉ W := by
      intro h
      have h0 : 0 ∈ W.val.map (G.dist x) := by
        rw [heq]
        exact Multiset.mem_map.mpr ⟨y, h, SimpleGraph.dist_self⟩
      obtain ⟨w, hwW, hxw⟩ := Multiset.mem_map.mp h0
      have : x = w := T.connected.dist_eq_zero_iff.mp hxw
      subst this
      exact hxW hwW
    obtain ⟨ux, eux, hdux⟩ := exists_adj_dist_eq_pred T hxd
    obtain ⟨uy, euy, hduy⟩ := exists_adj_dist_eq_pred T hdy
    have huxS : ux ∈ S := hg.2 x hxS ux (by rw [dist_eq_one_iff_adj.mpr eux]; omega)
    have huyS : uy ∈ S := hg.2 y hyS uy (by rw [dist_eq_one_iff_adj.mpr euy]; omega)
    have huxA : ux ∈ A := Finset.mem_sdiff.mpr ⟨huxS, fun h => by have := (Finset.mem_filter.mp h).2.2; omega⟩
    have huyA : uy ∈ A := Finset.mem_sdiff.mpr ⟨huyS, fun h => by have := (Finset.mem_filter.mp h).2.2; omega⟩
    have hmapx := leaf_map_succ T hht.1 hWS eux hdux hxd hxW
    have hmapy := leaf_map_succ T hht.1 hWS euy hduy hdy hyW
    rw [hmapx, hmapy] at heq
    have hmapu : W.val.map (G.dist ux) = W.val.map (G.dist uy) :=
      Multiset.map_injective Nat.succ_injective heq
    have hu_eq : ux = uy := hresA ux huxA uy huyA hmapu
    subst hu_eq
    have hux_side : G.dist b ux + 1 = G.dist c ux := by
      rcases dirs T eb ux with h | h
      · exfalso
        have hac := across T eb h hxb
        have h1 : G.dist ux x = 1 := dist_eq_one_iff_adj.mpr eux
        omega
      · exact h
    have hy_side : G.dist b y + 1 = G.dist c y := by
      rcases dirs T eb y with h | h
      · exfalso
        have hac := across T eb h hux_side
        have h1 : G.dist y ux = 1 := dist_eq_one_iff_adj.mpr euy.symm
        omega
      · exact h
    have hxR : x ∉ R := fun h => hinact x h hxb hxd
    have hyR : y ∉ R := fun h => hinact y h hy_side hdy
    have hRmap : R.val.map (G.dist x) = R.val.map (G.dist y) := by
      rw [leaf_map_succ T hht.1 hRS eux hdux hxd hxR,
          leaf_map_succ T hht.1 hRS euy hdux hdy hyR]
    exact hedR x hxS y hyS (by omega) hRmap
  intro x hxS y hyS heq
  by_cases hxL : x ∈ Lb
  · exact hstep_res x hxS y hyS hxL heq
  · by_cases hyL : y ∈ Lb
    · exact (hstep_res y hyS x hxS hyL heq.symm).symm
    · exact hresA x (Finset.mem_sdiff.mpr ⟨hxS, hxL⟩) y (Finset.mem_sdiff.mpr ⟨hyS, hyL⟩) heq

lemma h1_profile_pigeonhole {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {c : V} {k : ℕ}
    (T : G.IsTree)
    (hg : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (hht : (∀ x ∈ S, G.dist c x ≤ k + 1) ∧ ∃ x ∈ S, G.dist c x = k + 1)
    (hf : ∃ W ⊆ S, ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (hih : ∀ A : Finset V, A.card < S.card → ∀ a i,
      (a ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist a y + G.dist y x = G.dist a x → y ∈ A) →
      ((∀ x ∈ A, G.dist a x ≤ i + 1) ∧ ∃ x ∈ A, G.dist a x = i + 1) →
      (∃ W ⊆ A, ∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
        W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) →
      (∃ W, W ⊆ A ∧ a ∉ W ∧
        (∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
          W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
        (∃ x ∈ W, G.dist a x = i + 1) ∧
        W.card + (i + 1) ≤ A.card ∧ (i + 1 + 1 < A.card → W.card + (i + 1) < A.card)) ∧
      ((∃ b, b ∈ A ∧ G.Adj a b ∧
        ((∀ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x ≤ i + 1) ∧
          ∃ x ∈ A.filter (fun x => G.dist a x + 1 = G.dist b x), G.dist a x = i + 1) ∧
        ((∀ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x ≤ i) ∧
          ∃ x ∈ A.filter (fun x => G.dist b x + 1 = G.dist a x), G.dist b x = i)) →
        ∃ W ⊆ A, a ∉ W ∧
          (∀ x ∈ A, ∀ y ∈ A, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
          (∃ x ∈ W, G.dist a x = i + 1) ∧ W.card + 2 * (i + 1) ≤ A.card + 1))
    (htied : ∀ b,
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ k + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = k + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ k) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k)) →
      ∀ W U,
        (W ⊆ S.filter (fun x => G.dist c x + 1 = G.dist b x) ∧
          (∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x),
            ∀ y ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x),
            G.dist c x = G.dist c y → W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
          ∃ x ∈ W, G.dist c x = k + 1) →
        (U ⊆ S.filter (fun x => G.dist b x + 1 = G.dist c x) ∧
          (∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x),
            ∀ y ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x),
            G.dist b x = G.dist b y → U.val.map (G.dist x) = U.val.map (G.dist y) → x = y) ∧
          ∃ x ∈ U, G.dist b x = k) →
        c ∉ W → W.card + U.card + 2 * (k + 1) ≤ S.card + 1 →
        ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
          (((W ∪ U).filter (fun x => G.dist a x + 1 = G.dist c x)).val.map (G.dist c) |>.count (k + 1),
           ((W ∪ U).filter (fun x => G.dist a x + 1 = G.dist c x)).val.map (G.dist c) |>.count k) =
          (((W ∪ U).filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c) |>.count (k + 1),
           ((W ∪ U).filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c) |>.count k))
    (b₁ b₂ b₃ : V) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hb₁ : b₁ ∈ S ∧ G.Adj c b₁ ∧ ∃ x ∈ S, G.dist b₁ x + 1 = G.dist c x ∧ G.dist b₁ x = k)
    (hb₂ : b₂ ∈ S ∧ G.Adj c b₂ ∧ ∃ x ∈ S, G.dist b₂ x + 1 = G.dist c x ∧ G.dist b₂ x = k)
    (hb₃ : b₃ ∈ S ∧ G.Adj c b₃ ∧ ∃ x ∈ S, G.dist b₃ x + 1 = G.dist c x ∧ G.dist b₃ x = k)
    (b : V)
    (hcut : b ∈ S ∧ G.Adj c b ∧
      ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ k + 1) ∧
        ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = k + 1) ∧
      ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ k) ∧
        ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k))
    (Q : Finset (ℕ × ℕ))
    (hQ : ∀ q ∈ Q, ∃ U,
      (U ⊆ S.filter (fun x => G.dist b x + 1 = G.dist c x) ∧
        (∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x),
          ∀ y ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x),
          G.dist b x = G.dist b y → U.val.map (G.dist x) = U.val.map (G.dist y) → x = y) ∧
        ∃ x ∈ U, G.dist b x = k) ∧
      (((U.filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c)).count (k + 1),
       ((U.filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c)).count k) = q)
    (hbig : ∀ Tset : Finset V,
      (∀ a ∈ Tset,
        (a ∈ S ∧ G.Adj c a ∧
          ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist a x), G.dist c x ≤ k + 1) ∧
            ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist a x), G.dist c x = k + 1) ∧
          ((∀ x ∈ S.filter (fun x => G.dist a x + 1 = G.dist c x), G.dist a x ≤ k) ∧
            ∃ x ∈ S.filter (fun x => G.dist a x + 1 = G.dist c x), G.dist a x = k)) ∧ a ≠ b) →
      Tset.card < Q.card) :
    False := by
  classical
  obtain ⟨hbS, eb, hht_c, hht_b⟩ := hcut
  let Sc := S.filter fun x => G.dist c x + 1 = G.dist b x
  let Sb := S.filter fun x => G.dist b x + 1 = G.dist c x
  have hjoin := join T eb S
  have hSb_pos : 0 < Sb.card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS, center eb.symm⟩⟩
  have hjs : Sc.card + Sb.card = S.card := hjoin.2.1
  have hSc_card : Sc.card < S.card := by omega
  obtain ⟨hg_c, _⟩ := restrictG T eb hg hbS
  obtain ⟨hf_c, _⟩ := restrictF T eb hf
  obtain ⟨u, v, huv, hub, hvb, hu_mem, hv_mem⟩ := two_other_tall (b := b) h12 h13 h23
  have get_info : ∀ z, (z = b₁ ∨ z = b₂ ∨ z = b₃) →
      z ∈ S ∧ G.Adj c z ∧ ∃ x ∈ S, G.dist z x + 1 = G.dist c x ∧ G.dist z x = k := by
    rintro z (rfl | rfl | rfl) <;> assumption
  obtain ⟨huS, eu, xu, hxuS, hxuside, hxud⟩ := get_info u hu_mem
  obtain ⟨hvS, ev, xv, hxvS, hxvside, hxvd⟩ := get_info v hv_mem
  have hSc_fork : ∃ b', b' ∈ Sc ∧ G.Adj c b' ∧
      ((∀ x ∈ Sc.filter (fun x => G.dist c x + 1 = G.dist b' x), G.dist c x ≤ k + 1) ∧
        ∃ x ∈ Sc.filter (fun x => G.dist c x + 1 = G.dist b' x), G.dist c x = k + 1) ∧
      ((∀ x ∈ Sc.filter (fun x => G.dist b' x + 1 = G.dist c x), G.dist b' x ≤ k) ∧
        ∃ x ∈ Sc.filter (fun x => G.dist b' x + 1 = G.dist c x), G.dist b' x = k) := by
    have huSc : u ∈ Sc := Finset.mem_filter.mpr
      ⟨huS, other_branch_in_side T eb eu hub.symm (center eu.symm)⟩
    have hxuSc : xu ∈ Sc := Finset.mem_filter.mpr ⟨hxuS, other_branch_in_side T eb eu hub.symm hxuside⟩
    have hxvSc : xv ∈ Sc := Finset.mem_filter.mpr ⟨hxvS, other_branch_in_side T eb ev hvb.symm hxvside⟩
    refine ⟨u, huSc, eu,
      ⟨fun x hx => hht_c.1 x (Finset.mem_filter.mp hx).1, xv,
        Finset.mem_filter.mpr ⟨hxvSc, other_branch_in_side T eu ev huv hxvside⟩, by omega⟩,
      ⟨fun x hx => ?_, xu, Finset.mem_filter.mpr ⟨hxuSc, hxuside⟩, hxud⟩⟩
    obtain ⟨hxSc, hxside⟩ := Finset.mem_filter.mp hx
    have := hht_c.1 x hxSc
    omega
  obtain ⟨W, hWSc, hcW, hresW, hactW, hbudW⟩ := (hih Sc hSc_card c k hg_c hht_c hf_c).2 hSc_fork
  let Tset := S.filter fun a =>
    (a ∈ S ∧ G.Adj c a ∧
      ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist a x), G.dist c x ≤ k + 1) ∧
        ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist a x), G.dist c x = k + 1) ∧
      ((∀ x ∈ S.filter (fun x => G.dist a x + 1 = G.dist c x), G.dist a x ≤ k) ∧
        ∃ x ∈ S.filter (fun x => G.dist a x + 1 = G.dist c x), G.dist a x = k)) ∧ a ≠ b
  have hT_lt : Tset.card < Q.card := hbig Tset (fun a ha => (Finset.mem_filter.mp ha).2)
  let pf := fun a =>
    (((W.filter (fun x => G.dist a x + 1 = G.dist c x)).val.map (G.dist c)).count (k + 1),
     ((W.filter (fun x => G.dist a x + 1 = G.dist c x)).val.map (G.dist c)).count k)
  have himg_lt : (Tset.image pf).card < Q.card :=
    lt_of_le_of_lt Finset.card_image_le hT_lt
  obtain ⟨q, hqQ, hqnot⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
  obtain ⟨U, hUact, hUq⟩ := hQ q hqQ
  have hUcard : U.card ≤ Sb.card := Finset.card_le_card hUact.1
  have hbud_WU : W.card + U.card + 2 * (k + 1) ≤ S.card + 1 := by omega
  have hWact : W ⊆ Sc ∧
      (∀ x ∈ Sc, ∀ y ∈ Sc, G.dist c x = G.dist c y →
        W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      ∃ x ∈ W, G.dist c x = k + 1 :=
    ⟨hWSc, fun x hx y hy _ => hresW x hx y hy, hactW⟩
  obtain ⟨a, haS, ea, hab, htie⟩ := htied b ⟨hbS, eb, hht_c, hht_b⟩ W U hWact hUact hcW hbud_WU
  clear hih htied hQ hbig hSc_fork hWact get_info hb₁ hb₂ hb₃ hf_c hg_c hjoin
  have hWU_b : (W ∪ U).filter (fun x => G.dist b x + 1 = G.dist c x) =
      U.filter (fun x => G.dist b x + 1 = G.dist c x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxW | hxU, hxd⟩
      · have := (Finset.mem_filter.mp (hWSc hxW)).2
        omega
      · exact ⟨hxU, hxd⟩
    · rintro ⟨hxU, hxd⟩
      exact ⟨.inr hxU, hxd⟩
  have hWU_a : (W ∪ U).filter (fun x => G.dist a x + 1 = G.dist c x) =
      W.filter (fun x => G.dist a x + 1 = G.dist c x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxW | hxU, hxd⟩
      · exact ⟨hxW, hxd⟩
      · have hxb := (Finset.mem_filter.mp (hUact.1 hxU)).2
        have hxa := other_branch_in_side T ea eb hab hxb
        omega
    · rintro ⟨hxW, hxd⟩
      exact ⟨.inl hxW, hxd⟩
  rw [hWU_a, hWU_b] at htie
  have hpfa : pf a = q := htie.trans hUq
  have ha_tall : a ∈ Tset := by
    refine Finset.mem_filter.mpr ⟨haS, ⟨haS, ea, ?_, ?_⟩, hab⟩
    · refine ⟨fun x hx => hht.1 x (Finset.mem_filter.mp hx).1, ?_⟩
      obtain ⟨xb, hxb, dxb⟩ := hht_b.2
      obtain ⟨hxbS, hxbside⟩ := Finset.mem_filter.mp hxb
      exact ⟨xb, Finset.mem_filter.mpr ⟨hxbS, other_branch_in_side T ea eb hab hxbside⟩, by omega⟩
    · refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hxS, hxside⟩ := Finset.mem_filter.mp hx
        have := hht.1 x hxS
        omega
      · obtain ⟨xu', hxu'U, dxu'⟩ := hUact.2.2
        have hxu'side := (Finset.mem_filter.mp (hUact.1 hxu'U)).2
        have hpos_U : 0 < ((U.filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c)).count (k + 1) := by
          rw [Multiset.count_pos]
          refine Multiset.mem_map.mpr ⟨xu', ?_, by omega⟩
          exact Finset.mem_filter.mpr ⟨hxu'U, hxu'side⟩
        have hpos_W : 0 < ((W.filter (fun x => G.dist a x + 1 = G.dist c x)).val.map (G.dist c)).count (k + 1) := by
          have hfst := congrArg Prod.fst htie
          dsimp only at hfst
          omega
        rw [Multiset.count_pos] at hpos_W
        obtain ⟨xa, hxaW, dxa⟩ := Multiset.mem_map.mp hpos_W
        obtain ⟨hxaWm, hxaside⟩ := Finset.mem_filter.mp hxaW
        have hxaS : xa ∈ S := (Finset.mem_filter.mp (hWSc hxaWm)).1
        exact ⟨xa, Finset.mem_filter.mpr ⟨hxaS, hxaside⟩, by omega⟩
  exact hqnot (Finset.mem_image.mpr ⟨a, ha_tall, hpfa⟩)

lemma h1_k_eq_one {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {c : V}
    (T : G.IsTree)
    (hht : (∀ x ∈ S, G.dist c x ≤ 1 + 1) ∧ ∃ x ∈ S, G.dist c x = 1 + 1)
    (hf : ∃ W ⊆ S, ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      W.val.map (G.dist x) = W.val.map (G.dist y) → x = y)
    (hforced : ∀ b,
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ 1 + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = 1 + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = 1)) →
      ∀ R ⊆ S, (∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
        R.val.map (G.dist x) = R.val.map (G.dist y) → x = y) →
      ∃ x ∈ R, G.dist b x + 1 = G.dist c x ∧ G.dist c x = 1 + 1)
    (hcS : c ∈ S)
    (b₁ b₂ b₃ : V) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hb₁ : b₁ ∈ S ∧ G.Adj c b₁ ∧ ∃ x ∈ S, G.dist b₁ x + 1 = G.dist c x ∧ G.dist b₁ x = 1)
    (hb₂ : b₂ ∈ S ∧ G.Adj c b₂ ∧ ∃ x ∈ S, G.dist b₂ x + 1 = G.dist c x ∧ G.dist b₂ x = 1)
    (hb₃ : b₃ ∈ S ∧ G.Adj c b₃ ∧ ∃ x ∈ S, G.dist b₃ x + 1 = G.dist c x ∧ G.dist b₃ x = 1) :
    ∃ W ⊆ S, c ∉ W ∧
      (∀ x ∈ S, ∀ y ∈ S, W.val.map (G.dist x) = W.val.map (G.dist y) → x = y) ∧
      (∃ x ∈ W, G.dist c x = 1 + 1) ∧ W.card + 2 * (1 + 1) ≤ S.card + 1 := by
  obtain ⟨R₀, hR₀S, hedR₀⟩ := hf
  let R := R₀.erase c
  have hRS : R ⊆ S := (Finset.erase_subset c R₀).trans hR₀S
  have hcR : c ∉ R := Finset.notMem_erase c R₀
  have hedR : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
      R.val.map (G.dist x) = R.val.map (G.dist y) → x = y := ed_erase_root hedR₀
  have mk_cut : ∀ {b b' : V}, b ≠ b' →
      (b ∈ S ∧ G.Adj c b ∧ ∃ x ∈ S, G.dist b x + 1 = G.dist c x ∧ G.dist b x = 1) →
      (b' ∈ S ∧ G.Adj c b' ∧ ∃ x ∈ S, G.dist b' x + 1 = G.dist c x ∧ G.dist b' x = 1) →
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ 1 + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = 1 + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = 1)) := by
    intro b b' hne ⟨hbS, eb, x, hxS, hxside, hxd⟩ ⟨_, eb', x', hx'S, hx'side, hx'd⟩
    refine ⟨hbS, eb, ⟨fun z hz => hht.1 z (Finset.mem_filter.mp hz).1, x',
      Finset.mem_filter.mpr ⟨hx'S, other_branch_in_side T eb eb' hne hx'side⟩, by omega⟩,
      ⟨fun z hz => ?_, x, Finset.mem_filter.mpr ⟨hxS, hxside⟩, hxd⟩⟩
    obtain ⟨hzS, hzside⟩ := Finset.mem_filter.mp hz
    have := hht.1 z hzS
    omega
  by_cases hbud : R.card + 2 * (1 + 1) ≤ S.card + 1
  · exact lift_ed_to_good T hht.1 hRS hcR hedR hbud hb₁.2.1 hb₂.2.1 h12
      (hforced b₁ (mk_cut h12 hb₁ hb₂) R hRS hedR)
      (hforced b₂ (mk_cut h12.symm hb₂ hb₁) R hRS hedR)
  exfalso
  let B₁ := S.filter fun x => G.dist b₁ x + 1 = G.dist c x
  let B₂ := S.filter fun x => G.dist b₂ x + 1 = G.dist c x
  let B₃ := S.filter fun x => G.dist b₃ x + 1 = G.dist c x
  have hd12 : Disjoint (B₁ \ R) (B₂ \ R) :=
    (branches_disjoint T S hb₁.2.1 hb₂.2.1 h12).mono Finset.sdiff_subset Finset.sdiff_subset
  have hd13 : Disjoint (B₁ \ R) (B₃ \ R) :=
    (branches_disjoint T S hb₁.2.1 hb₃.2.1 h13).mono Finset.sdiff_subset Finset.sdiff_subset
  have hd23 : Disjoint (B₂ \ R) (B₃ \ R) :=
    (branches_disjoint T S hb₂.2.1 hb₃.2.1 h23).mono Finset.sdiff_subset Finset.sdiff_subset
  have hsub_un : (B₁ \ R) ∪ (B₂ \ R) ∪ (B₃ \ R) ⊆ (S \ R).erase c := by
    intro x hx
    have hnotc : ∀ {b : V}, G.Adj c b → x ∈ S.filter (fun y => G.dist b y + 1 = G.dist c y) → x ≠ c := by
      intro b eb hxm hxc
      subst hxc
      have h1 := (Finset.mem_filter.mp hxm).2
      rw [SimpleGraph.dist_self] at h1
      omega
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
    rcases hx with (⟨hxB, hxR⟩ | ⟨hxB, hxR⟩) | ⟨hxB, hxR⟩
    · exact ⟨hnotc hb₁.2.1 hxB, (Finset.mem_filter.mp hxB).1, hxR⟩
    · exact ⟨hnotc hb₂.2.1 hxB, (Finset.mem_filter.mp hxB).1, hxR⟩
    · exact ⟨hnotc hb₃.2.1 hxB, (Finset.mem_filter.mp hxB).1, hxR⟩
  have hcard_sum : (B₁ \ R).card + (B₂ \ R).card + (B₃ \ R).card ≤ 1 := by
    have h1 := Finset.card_le_card hsub_un
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12] at h1
    have hcm : c ∈ S \ R := Finset.mem_sdiff.mpr ⟨hcS, hcR⟩
    have her : ((S \ R).erase c).card + 1 = (S \ R).card := Finset.card_erase_add_one hcm
    have hsd : (S \ R).card + R.card = S.card := Finset.card_sdiff_add_card_eq_card hRS
    omega
  have two_full : ∃ u v : V, u ≠ v ∧
      (u ∈ S ∧ G.Adj c u ∧ ∃ x ∈ S, G.dist u x + 1 = G.dist c x ∧ G.dist u x = 1) ∧
      (v ∈ S ∧ G.Adj c v ∧ ∃ x ∈ S, G.dist v x + 1 = G.dist c x ∧ G.dist v x = 1) ∧
      (S.filter fun x => G.dist u x + 1 = G.dist c x) ⊆ R ∧
      (S.filter fun x => G.dist v x + 1 = G.dist c x) ⊆ R := by
    by_cases h1 : (B₁ \ R).card = 0
    · by_cases h2 : (B₂ \ R).card = 0
      · exact ⟨b₁, b₂, h12, hb₁, hb₂,
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1),
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2)⟩
      · have h3 : (B₃ \ R).card = 0 := by omega
        exact ⟨b₁, b₃, h13, hb₁, hb₃,
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1),
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h3)⟩
    · have h2 : (B₂ \ R).card = 0 := by omega
      have h3 : (B₃ \ R).card = 0 := by omega
      exact ⟨b₂, b₃, h23, hb₂, hb₃,
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2),
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h3)⟩
  obtain ⟨u, v, huv, ⟨huS, eu, xu, hxuS, hxuside, hxud⟩, ⟨hvS, ev, xv, hxvS, hxvside, hxvd⟩, huR, hvR⟩ := two_full
  have full_is_pair : ∀ {b x : V}, b ∈ S → G.Adj c b → x ∈ S →
      G.dist b x + 1 = G.dist c x → G.dist b x = 1 →
      (S.filter fun z => G.dist b z + 1 = G.dist c z) ⊆ R →
      (S.filter fun z => G.dist b z + 1 = G.dist c z) = {b, x} := by
    intro b x hbS eb hxS hxside hxd hsub
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzS, hzside⟩
      have hdz : G.dist c z ≤ 2 := hht.1 z hzS
      have hdbz : G.dist b z = 0 ∨ G.dist b z = 1 := by omega
      rcases hdbz with h0 | h1
      · left; exact (T.connected.dist_eq_zero_iff.mp h0).symm
      · right
        by_contra hzx
        have hzR : z ∈ R := hsub (Finset.mem_filter.mpr ⟨hzS, hzside⟩)
        have hxR : x ∈ R := hsub (Finset.mem_filter.mpr ⟨hxS, hxside⟩)
        have ebz : G.Adj b z := dist_eq_one_iff_adj.mp h1
        have ebx : G.Adj b x := dist_eq_one_iff_adj.mp hxd
        let R' := (R.erase z).erase x
        have hRval : R.val = z ::ₘ x ::ₘ R'.val := by
          have h1' := Multiset.cons_erase (show z ∈ R.val from hzR)
          have h2' := Multiset.cons_erase (show x ∈ (R.erase z).val from Finset.mem_erase.mpr ⟨Ne.symm hzx, hxR⟩)
          change z ::ₘ (R.erase z).val = R.val at h1'
          change x ::ₘ R'.val = (R.erase z).val at h2'
          rw [← h1', ← h2']
        have htail : R'.val.map (G.dist z) = R'.val.map (G.dist x) := by
          have hzR' : z ∉ R' := by simp [R']
          have hxR' : x ∉ R' := by simp [R']
          have hR'S : R' ⊆ S := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hRS)
          have hdb : G.dist c b = 1 := dist_eq_one_iff_adj.mpr eb
          rw [leaf_map_succ T hht.1 hR'S ebz hdb (by omega) hzR',
              leaf_map_succ T hht.1 hR'S ebx hdb (by omega) hxR']
        have hcoll : R.val.map (G.dist z) = R.val.map (G.dist x) := by
          rw [hRval, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
            SimpleGraph.dist_self, SimpleGraph.dist_self, SimpleGraph.dist_comm (u := z) (v := x), htail, Multiset.cons_swap]
        exact hzx (hedR z hzS x hxS (by omega) hcoll)
    · rintro (rfl | rfl)
      · exact ⟨hbS, center eb.symm⟩
      · exact ⟨hxS, hxside⟩
  have hBu : (S.filter fun z => G.dist u z + 1 = G.dist c z) = {u, xu} :=
    full_is_pair huS eu hxuS hxuside hxud huR
  have hBv : (S.filter fun z => G.dist v z + 1 = G.dist c z) = {v, xv} :=
    full_is_pair hvS ev hxvS hxvside hxvd hvR
  have huxu : u ≠ xu := by rintro rfl; simp at hxud
  have hvxv : v ≠ xv := by rintro rfl; simp at hxvd
  have hdisj_uv : Disjoint ({u, xu} : Finset V) {v, xv} := by
    rw [← hBu, ← hBv]
    exact branches_disjoint T S eu ev huv
  have hsub_u : ({u, xu} : Finset V) ⊆ R := hBu ▸ huR
  have hsub_v : ({v, xv} : Finset V) ⊆ R := hBv ▸ hvR
  let Rest := R \ ({u, xu} ∪ {v, xv})
  have hR_split : R.val = ({u, xu} : Finset V).val + ({v, xv} : Finset V).val + Rest.val := by
    have hun_sub : ({u, xu} : Finset V) ∪ {v, xv} ⊆ R := Finset.union_subset hsub_u hsub_v
    have hdisj_rest : Disjoint (({u, xu} : Finset V) ∪ {v, xv}) Rest := Finset.disjoint_sdiff
    have heq : (({u, xu} : Finset V).disjUnion {v, xv} hdisj_uv).disjUnion Rest (by
        simpa [Finset.disjUnion_eq_union] using hdisj_rest) = R := by
      ext z
      simp only [Finset.mem_disjUnion, Rest, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ((h | h) | ⟨h, _⟩)
        · exact hsub_u h
        · exact hsub_v h
        · exact h
      · intro hz
        by_cases h1 : z ∈ ({u, xu} : Finset V) ∨ z ∈ ({v, xv} : Finset V)
        · exact .inl h1
        · exact .inr ⟨hz, by simpa using h1⟩
    rw [← heq]
    rfl
  have hRest_eq : Rest.val.map (G.dist u) = Rest.val.map (G.dist v) := by
    refine Multiset.map_congr rfl fun w hw => ?_
    have hwRest : w ∈ Rest := hw
    obtain ⟨hwR, hwnot⟩ := Finset.mem_sdiff.mp hwRest
    have hwS := hRS hwR
    have hwu : G.dist c w + 1 = G.dist u w := by
      rcases dirs T eu w with h | h
      · exact h
      · exfalso
        have : w ∈ ({u, xu} : Finset V) := hBu ▸ Finset.mem_filter.mpr ⟨hwS, h⟩
        exact hwnot (Finset.mem_union_left _ this)
    have hwv : G.dist c w + 1 = G.dist v w := by
      rcases dirs T ev w with h | h
      · exact h
      · exfalso
        have : w ∈ ({v, xv} : Finset V) := hBv ▸ Finset.mem_filter.mpr ⟨hwS, h⟩
        exact hwnot (Finset.mem_union_right _ this)
    omega
  have hpair_val : ∀ a b : V, a ≠ b → ({a, b} : Finset V).val = a ::ₘ b ::ₘ 0 := by
    intro a b hab
    rw [Finset.insert_val_of_notMem (by simp [hab])]
    rfl
  have hduv : G.dist u v = 2 := by
    have hv_on_c : G.dist c v + 1 = G.dist u v :=
      other_branch_in_side T eu ev huv (center ev.symm)
    have := dist_eq_one_iff_adj.mpr ev
    omega
  have hduxv : G.dist u xv = 3 := by
    have := other_branch_in_side T eu ev huv hxvside
    omega
  have hdvxu : G.dist v xu = 3 := by
    have := other_branch_in_side T ev eu huv.symm hxuside
    omega
  have hcoll_uv : R.val.map (G.dist u) = R.val.map (G.dist v) := by
    rw [hR_split, Multiset.map_add, Multiset.map_add, Multiset.map_add, Multiset.map_add,
        hRest_eq, hpair_val u xu huxu, hpair_val v xv hvxv]
    simp only [Multiset.map_cons, Multiset.map_zero, SimpleGraph.dist_self, hxud, hxvd, hduv, hduxv, hdvxu,
        SimpleGraph.dist_comm (u := v) (v := u)]
    congr 1
    rw [add_comm (0 ::ₘ 1 ::ₘ 0) (2 ::ₘ 3 ::ₘ 0)]
  have hdu : G.dist c u = 1 := dist_eq_one_iff_adj.mpr eu
  have hdv : G.dist c v = 1 := dist_eq_one_iff_adj.mpr ev
  exact huv (hedR u huS v hvS (by omega) hcoll_uv)

/-- Complete proof of H1. -/
theorem h1_proof : H1 := by
  intro V _ G S c k
  dsimp only
  intro ⟨T, hg, hht, hf, hih, hkpos, _, _, htied⟩ hMany hcases
  obtain ⟨b₁, b₂, b₃, h12, h13, h23, hb₁, hb₂, hb₃⟩ := three_tall_branches T hg hht hMany
  rcases hcases with hk1 | ⟨b, hcut, R, hRS, hedR, hinact⟩ | ⟨b, hcut, Q, hQ, hbig⟩
  · subst hk1
    by_cases hinact : ∃ b,
        (b ∈ S ∧ G.Adj c b ∧
          ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ 1 + 1) ∧
            ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = 1 + 1) ∧
          ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ 1) ∧
            ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = 1)) ∧
        ∃ R ⊆ S, (∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
          R.val.map (G.dist x) = R.val.map (G.dist y) → x = y) ∧
          ∀ x ∈ R, G.dist b x + 1 = G.dist c x → G.dist c x ≠ 1 + 1
    · obtain ⟨b, hcut, R, hRS, hedR, hin⟩ := hinact
      exact h1_inactive_peel T hg hht hih hkpos b₁ b₂ b₃ h12 h13 h23 hb₁ hb₂ hb₃
        b hcut.1 hcut.2.1 hcut.2.2.2.2 R hRS hedR hin
    · push Not at hinact
      exact h1_k_eq_one T hht hf hinact hg.1 b₁ b₂ b₃ h12 h13 h23 hb₁ hb₂ hb₃
  · exact h1_inactive_peel T hg hht hih hkpos b₁ b₂ b₃ h12 h13 h23 hb₁ hb₂ hb₃
      b hcut.1 hcut.2.1 hcut.2.2.2.2 R hRS hedR hinact
  · exact False.elim (h1_profile_pigeonhole T hg hht hf hih htied
      b₁ b₂ b₃ h12 h13 h23 hb₁ hb₂ hb₃ b hcut Q hQ hbig)

/-- Main sub-reduction theorem for arxiv-1908.05879.R1.H2.R3.H2. -/
theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R3.H2 := by
  intro h1 h2 V _ G S c k
  dsimp only
  intro ⟨T, hg, hht, hf, hih, hkpos, hbigS, hfork, htied⟩ hMany
  by_cases hk1 : k = 1
  · exact h1 V G S c k ⟨T, hg, hht, hf, hih, hkpos, hbigS, hfork, htied⟩ hMany (Or.inl hk1)
  by_cases hinact : ∃ b,
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ k + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = k + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ k) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k)) ∧
      ∃ R ⊆ S, (∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
        R.val.map (G.dist x) = R.val.map (G.dist y) → x = y) ∧
        ∀ x ∈ R, G.dist b x + 1 = G.dist c x → G.dist c x ≠ k + 1
  · exact h1 V G S c k ⟨T, hg, hht, hf, hih, hkpos, hbigS, hfork, htied⟩ hMany (Or.inr (Or.inl hinact))
  by_cases hprof : ∃ b,
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ k + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = k + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ k) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k)) ∧
      ∃ Q : Finset (ℕ × ℕ),
        (∀ q ∈ Q, ∃ U,
          (U ⊆ S.filter (fun x => G.dist b x + 1 = G.dist c x) ∧
            (∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x),
              ∀ y ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x),
              G.dist b x = G.dist b y → U.val.map (G.dist x) = U.val.map (G.dist y) → x = y) ∧
            ∃ x ∈ U, G.dist b x = k) ∧
          (((U.filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c)).count (k + 1),
           ((U.filter (fun x => G.dist b x + 1 = G.dist c x)).val.map (G.dist c)).count k) = q) ∧
        ∀ Tset : Finset V,
          (∀ a ∈ Tset,
            (a ∈ S ∧ G.Adj c a ∧
              ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist a x), G.dist c x ≤ k + 1) ∧
                ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist a x), G.dist c x = k + 1) ∧
              ((∀ x ∈ S.filter (fun x => G.dist a x + 1 = G.dist c x), G.dist a x ≤ k) ∧
                ∃ x ∈ S.filter (fun x => G.dist a x + 1 = G.dist c x), G.dist a x = k)) ∧ a ≠ b) →
          Tset.card < Q.card
  · exact h1 V G S c k ⟨T, hg, hht, hf, hih, hkpos, hbigS, hfork, htied⟩ hMany (Or.inr (Or.inr hprof))
  push Not at hinact hprof
  have hk2 : 2 ≤ k := by omega
  obtain ⟨R, hRS, hcR, hedR, hbudR⟩ :=
    h2 V G S c k ⟨T, hg, hht, hf, hih, hk2, hbigS, hfork, htied⟩ hMany hinact hprof
  obtain ⟨b₁, b₂, b₃, h12, _, _, hb₁, hb₂, _⟩ := three_tall_branches T hg hht hMany
  have mk_cut : ∀ {b b' : V}, b ≠ b' →
      (b ∈ S ∧ G.Adj c b ∧ ∃ x ∈ S, G.dist b x + 1 = G.dist c x ∧ G.dist b x = k) →
      (b' ∈ S ∧ G.Adj c b' ∧ ∃ x ∈ S, G.dist b' x + 1 = G.dist c x ∧ G.dist b' x = k) →
      (b ∈ S ∧ G.Adj c b ∧
        ((∀ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x ≤ k + 1) ∧
          ∃ x ∈ S.filter (fun x => G.dist c x + 1 = G.dist b x), G.dist c x = k + 1) ∧
        ((∀ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x ≤ k) ∧
          ∃ x ∈ S.filter (fun x => G.dist b x + 1 = G.dist c x), G.dist b x = k)) := by
    intro b b' hne ⟨hbS, eb, x, hxS, hxside, hxd⟩ ⟨_, eb', x', hx'S, hx'side, hx'd⟩
    refine ⟨hbS, eb, ⟨fun z hz => hht.1 z (Finset.mem_filter.mp hz).1, x',
      Finset.mem_filter.mpr ⟨hx'S, other_branch_in_side T eb eb' hne hx'side⟩, by omega⟩,
      ⟨fun z hz => ?_, x, Finset.mem_filter.mpr ⟨hxS, hxside⟩, hxd⟩⟩
    obtain ⟨hzS, hzside⟩ := Finset.mem_filter.mp hz
    have := hht.1 z hzS
    omega
  exact lift_ed_to_good T hht.1 hRS hcR hedR hbudR hb₁.2.1 hb₂.2.1 h12
    (hinact b₁ (mk_cut h12 hb₁ hb₂) R hRS hedR)
    (hinact b₂ (mk_cut h12.symm hb₂ hb₁) R hRS hedR)

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
