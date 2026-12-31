import OMAStatements.S_mo_301361_c2

/-!
Plan of the proof. Write A for the matrix of the second boundary, with f columns.

1. Cauchy-Binet in a form without subsets (`cb2`): f! det(Aᵀ A) is the sum, over all maps g
   from the columns to the edges, of the squared minor det(A.submatrix g id).
2. If a minor is nonzero then g is injective and the edges not chosen by g form a spanning
   tree (`tree_of_det`): a cut of a disconnected subgraph gives a left kernel vector, and a
   fundamental cycle of an extra edge would be a cycle vanishing on the chosen edges.
3. If the edges not chosen form a spanning tree, the minor is plus or minus m
   (`det_of_tree`): restriction to the chosen edges is an isomorphism from the cycle group to
   the integer vectors, so the minor is the index of the boundaries in the cycles.
4. Every spanning tree is obtained from exactly f! maps g (`fiber_card`).
-/

namespace OMA.P_mo_301361_c2
open OMA.S_mo_301361_c2
open Finset Equiv

section graph
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Pairing a vertex function with a column of `∂₁`. -/
lemma potential (φ : Fin n → ℤ) (e : Edge G) :
    ∑ v, φ v * bd1 G v e = φ e.1.2 - φ e.1.1 := by
  simp [bd1, mul_sub, Finset.sum_sub_distrib]

lemma potential_sum (φ : Fin n → ℤ) (z : Edge G → ℤ) :
    ∑ v, φ v * ((bd1 G).mulVec z) v = ∑ e, (φ e.1.2 - φ e.1.1) * z e := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← potential G φ e, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The chain of one edge, walked from `u` to `v`. -/
lemma edge_chain {u v : Fin n} (h : G.Adj u v) :
    ∃ c : Edge G → ℤ, (bd1 G).mulVec c = Pi.single v 1 - Pi.single u 1 ∧
      ∀ e, c e ≠ 0 → (e.1 = (u, v) ∨ e.1 = (v, u)) := by
  rcases lt_or_gt_of_ne h.ne with hlt | hlt
  · refine ⟨Pi.single (⟨(u, v), hlt, h⟩ : Edge G) 1, ?_, ?_⟩
    · rw [Matrix.mulVec_single_one]
      funext w
      simp [bd1, Pi.single_apply]
    · intro e he
      left
      by_contra hne
      apply he
      rw [Pi.single_apply, if_neg]
      intro h2
      exact hne (by rw [h2])
  · refine ⟨-Pi.single (⟨(v, u), hlt, h.symm⟩ : Edge G) 1, ?_, ?_⟩
    · rw [Matrix.mulVec_neg, Matrix.mulVec_single_one]
      funext w
      simp [bd1, Pi.single_apply]
    · intro e he
      right
      by_contra hne
      apply he
      rw [Pi.neg_apply, Pi.single_apply, if_neg, neg_zero]
      intro h2
      exact hne (by rw [h2])

/-- A walk in a subgraph `H` gives a chain on the edges of `H` with boundary `[y] - [x]`. -/
lemma walk_chain {H : SimpleGraph (Fin n)} (hH : H ≤ G) {x y : Fin n} (p : H.Walk x y) :
    ∃ c : Edge G → ℤ, (bd1 G).mulVec c = Pi.single y 1 - Pi.single x 1 ∧
      ∀ e, c e ≠ 0 → H.Adj e.1.1 e.1.2 := by
  induction p with
  | nil => exact ⟨0, by simp, fun e he => absurd rfl he⟩
  | cons h p ih =>
    obtain ⟨c2, hc2, hs2⟩ := ih
    obtain ⟨c1, hc1, hs1⟩ := edge_chain G (hH h)
    refine ⟨c1 + c2, ?_, ?_⟩
    · rw [Matrix.mulVec_add, hc1, hc2]; abel
    · intro e he
      by_cases h1 : c1 e = 0
      · apply hs2
        intro h2
        apply he
        rw [Pi.add_apply, h1, h2, add_zero]
      · rcases hs1 e h1 with h3 | h3
        · rw [h3]; exact h
        · rw [h3]; exact h.symm

/-- Fundamental cycle of an edge outside a connected spanning subgraph. -/
lemma fund_cycle {H : SimpleGraph (Fin n)} (hH : H ≤ G) (hc : H.Connected) (e0 : Edge G)
    (he0 : ¬ H.Adj e0.1.1 e0.1.2) :
    ∃ z : Edge G → ℤ, (bd1 G).mulVec z = 0 ∧ z e0 = 1 ∧
      ∀ e, ¬ H.Adj e.1.1 e.1.2 → e ≠ e0 → z e = 0 := by
  obtain ⟨p⟩ := hc.preconnected e0.1.2 e0.1.1
  obtain ⟨c, hc1, hc2⟩ := walk_chain G hH p
  have hc0 : ∀ e, ¬ H.Adj e.1.1 e.1.2 → c e = 0 := by
    intro e he
    by_contra h
    exact he (hc2 e h)
  refine ⟨Pi.single e0 1 + c, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, hc1, Matrix.mulVec_single_one]
    funext w
    simp [bd1, Pi.single_apply]
  · rw [Pi.add_apply, hc0 e0 he0]; simp
  · intro e he hne
    rw [Pi.add_apply, hc0 e he, Pi.single_apply, if_neg hne, add_zero]

/-- A cycle supported on the edges of an acyclic subgraph is zero. -/
lemma acyclic_zero {H : SimpleGraph (Fin n)} (hac : H.IsAcyclic) (z : Edge G → ℤ)
    (hz : (bd1 G).mulVec z = 0) (hs : ∀ e, ¬ H.Adj e.1.1 e.1.2 → z e = 0) : z = 0 := by
  classical
  funext e
  by_contra hne
  have hadj : H.Adj e.1.1 e.1.2 := by
    by_contra h
    exact hne (hs e h)
  have hbr := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hac)
    (e := s(e.1.1, e.1.2)) (by simpa using hadj)
  rw [SimpleGraph.isBridge_iff] at hbr
  have hnr : ¬ (H.deleteEdges {s(e.1.1, e.1.2)}).Reachable e.1.1 e.1.2 := hbr
  let φ : Fin n → ℤ := fun w =>
    if (H.deleteEdges {s(e.1.1, e.1.2)}).Reachable e.1.1 w then 1 else 0
  have h0 := potential_sum G φ z
  rw [hz] at h0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
  have h1 : ∑ e', (φ e'.1.2 - φ e'.1.1) * z e' = (φ e.1.2 - φ e.1.1) * z e := by
    apply Finset.sum_eq_single e
    · intro e' _ hne'
      by_cases ha : H.Adj e'.1.1 e'.1.2
      · have hadj' : (H.deleteEdges {s(e.1.1, e.1.2)}).Adj e'.1.1 e'.1.2 := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨ha, ?_⟩
          intro hmem
          apply hne'
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Subtype.ext (Prod.ext h1 h2)
          · exfalso
            have a1 := e'.2.1
            have a2 := e.2.1
            rw [h1, h2] at a1
            exact lt_asymm a1 a2
        have hiff : (H.deleteEdges {s(e.1.1, e.1.2)}).Reachable e.1.1 e'.1.2 ↔
            (H.deleteEdges {s(e.1.1, e.1.2)}).Reachable e.1.1 e'.1.1 :=
          ⟨fun h => h.trans hadj'.symm.reachable, fun h => h.trans hadj'.reachable⟩
        have h2 : φ e'.1.2 = φ e'.1.1 := by
          simp only [φ, hiff]
        rw [h2, sub_self, zero_mul]
      · rw [hs e' ha, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ e) h
  rw [h1] at h0
  have hφ1 : φ e.1.1 = 1 := by simp [φ]
  have hφ2 : φ e.1.2 = 0 := by simp [φ, hnr]
  rw [hφ1, hφ2] at h0
  apply hne
  show z e = 0
  linarith

/-- If a spanning subgraph is not connected, a cut gives a nonzero vector that vanishes on its
edges and is orthogonal to all cycles. -/
lemma cut_vec (hG : G.Connected) {H : SimpleGraph (Fin n)} (hnc : ¬ H.Connected) :
    ∃ κ : Edge G → ℤ, κ ≠ 0 ∧ (∀ e, H.Adj e.1.1 e.1.2 → κ e = 0) ∧
      ∀ z, (bd1 G).mulVec z = 0 → ∑ e, κ e * z e = 0 := by
  classical
  obtain ⟨x0⟩ := hG.nonempty
  have hy : ∃ y, ¬ H.Reachable x0 y := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hnc
    exact (SimpleGraph.connected_iff _).mpr ⟨fun u v => (hall u).symm.trans (hall v), ⟨x0⟩⟩
  obtain ⟨y, hy⟩ := hy
  let φ : Fin n → ℤ := fun w => if H.Reachable x0 w then 1 else 0
  refine ⟨fun e => φ e.1.2 - φ e.1.1, ?_, ?_, ?_⟩
  · intro h0
    have hadj : ∀ u v, G.Adj u v → φ u = φ v := by
      intro u v huv
      rcases lt_or_gt_of_ne huv.ne with hlt | hlt
      · have h1 := congrFun h0 ⟨(u, v), hlt, huv⟩
        simp only [Pi.zero_apply] at h1
        linarith
      · have h1 := congrFun h0 ⟨(v, u), hlt, huv.symm⟩
        simp only [Pi.zero_apply] at h1
        linarith
    have hw : ∀ {a b : Fin n} (p : G.Walk a b), φ a = φ b := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h p ih => rw [hadj _ _ h, ih]
    obtain ⟨p⟩ := hG.preconnected x0 y
    have h2 := hw p
    simp [φ, hy] at h2
  · intro e he
    have hiff : H.Reachable x0 e.1.2 ↔ H.Reachable x0 e.1.1 :=
      ⟨fun h => h.trans he.symm.reachable, fun h => h.trans he.reachable⟩
    simp only [φ, hiff, sub_self]
  · intro z hz
    have h1 := potential_sum G φ z
    rw [hz] at h1
    simpa using h1.symm

end graph

section core
variable {n : ℕ} (G : SimpleGraph (Fin n)) {F : Type} [Fintype F] [DecidableEq F]
  (A : Matrix (Edge G) F ℤ) (m : ℕ)

/-- The spanning subgraph of the edges that are not chosen by `g`. -/
def Hg (g : F → Edge G) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ∀ j, (g j).1 ≠ (u, v) ∧ (g j).1 ≠ (v, u)
  symm := ⟨fun u v h => ⟨h.1.symm, fun j => ⟨(h.2 j).2, (h.2 j).1⟩⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

lemma Hg_adj (g : F → Edge G) (u v : Fin n) :
    (Hg G g).Adj u v ↔ (G.Adj u v ∧ ∀ j, (g j).1 ≠ (u, v) ∧ (g j).1 ≠ (v, u)) := Iff.rfl

lemma Hg_le (g : F → Edge G) : Hg G g ≤ G := fun u v h => ((Hg_adj G g u v).mp h).1

lemma Hg_edge (g : F → Edge G) (e : Edge G) : (Hg G g).Adj e.1.1 e.1.2 ↔ ∀ j, g j ≠ e := by
  constructor
  · intro h j hj
    exact (((Hg_adj G g _ _).mp h).2 j).1 (by rw [hj])
  · intro h
    refine (Hg_adj G g _ _).mpr ⟨e.2.2, fun j => ⟨fun h1 => h j (Subtype.ext h1), fun h1 => ?_⟩⟩
    have a1 := (g j).2.1
    rw [h1] at a1
    exact lt_asymm a1 e.2.1

variable {G A m}

/-- A cycle that vanishes on the chosen edges is zero when the minor is nonzero. -/
lemma no_cycle (hm : 0 < m)
    (hQ1 : ∀ z, (bd1 G).mulVec z = 0 → ∃ c, A.mulVec c = (m : ℤ) • z)
    (g : F → Edge G) (hD : (A.submatrix g id).det ≠ 0) (z : Edge G → ℤ)
    (hz : (bd1 G).mulVec z = 0) (hzg : ∀ j, z (g j) = 0) : z = 0 := by
  obtain ⟨c, hc⟩ := hQ1 z hz
  have h1 : (A.submatrix g id).mulVec c = 0 := by
    funext j
    show A.mulVec c (g j) = 0
    rw [hc]
    simp [hzg j]
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hD h1
  rw [hc0, Matrix.mulVec_zero] at hc
  funext e
  have h2 := congrFun hc e
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h2
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases mul_eq_zero.mp h2.symm with h3 | h3
  · exact absurd h3 hm'
  · exact h3

/-- A nonzero minor: the chosen edges are distinct and the others form a spanning tree. -/
lemma tree_of_det (hG : G.Connected) (hm : 0 < m)
    (hA : ∀ c, (bd1 G).mulVec (A.mulVec c) = 0)
    (hQ1 : ∀ z, (bd1 G).mulVec z = 0 → ∃ c, A.mulVec c = (m : ℤ) • z)
    (g : F → Edge G) (hD : (A.submatrix g id).det ≠ 0) :
    Function.Injective g ∧ (Hg G g).IsTree := by
  have hinj : Function.Injective g := by
    intro j j' h
    by_contra hne
    exact hD (Matrix.det_zero_of_row_eq hne (by ext k; simp [h]))
  have hconn : (Hg G g).Connected := by
    by_contra hnc
    obtain ⟨κ, hκ0, hκH, hκZ⟩ := cut_vec G hG hnc
    apply hD
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun j => κ (g j), ?_, ?_⟩
    · intro h0
      apply hκ0
      funext e
      by_cases he : ∃ j, g j = e
      · obtain ⟨j, rfl⟩ := he
        exact congrFun h0 j
      · simp only [not_exists] at he
        exact hκH e ((Hg_edge G g e).mpr he)
    · funext j
      show ∑ j', κ (g j') * A (g j') j = 0
      have hcol : (bd1 G).mulVec (fun e => A e j) = 0 := by
        have h1 := hA (Pi.single j 1)
        rwa [Matrix.mulVec_single_one] at h1
      rw [← hκZ _ hcol]
      rw [← Finset.sum_image (f := fun e => κ e * A e j) (fun a _ b _ h => hinj h)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have h2 : ∀ j, g j ≠ e := by
        intro j hj
        exact he (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [hκH e ((Hg_edge G g e).mpr h2), zero_mul]
  refine ⟨hinj, ?_⟩
  obtain ⟨T, hTH, hT⟩ := hconn.exists_isTree_le
  have hgT : ∀ j, ¬ T.Adj (g j).1.1 (g j).1.2 := by
    intro j h
    exact (Hg_edge G g (g j)).mp (hTH h) j rfl
  have hle : Hg G g ≤ T := by
    intro u v huv0
    have huv := (Hg_adj G g u v).mp huv0
    by_contra hT'
    rcases lt_or_gt_of_ne huv.1.ne with hlt | hlt
    · obtain ⟨z, hz, hz1, hz0⟩ := fund_cycle G (hTH.trans (Hg_le G g)) hT.1
        (⟨(u, v), hlt, huv.1⟩ : Edge G) hT'
      have h0 := no_cycle hm hQ1 g hD z hz (fun j => hz0 (g j) (hgT j)
        (fun h => (huv.2 j).1 (by rw [h])))
      rw [h0] at hz1
      simp at hz1
    · obtain ⟨z, hz, hz1, hz0⟩ := fund_cycle G (hTH.trans (Hg_le G g)) hT.1
        (⟨(v, u), hlt, huv.1.symm⟩ : Edge G) (fun h => hT' h.symm)
      have h0 := no_cycle hm hQ1 g hD z hz (fun j => hz0 (g j) (hgT j)
        (fun h => (huv.2 j).2 (by rw [h])))
      rw [h0] at hz1
      simp at hz1
  rw [le_antisymm hle hTH]
  exact hT

/-- When the unchosen edges form a spanning tree, the minor is `± m`. -/
lemma det_of_tree (hinjA : ∀ c, A.mulVec c = 0 → c = 0)
    (hA : ∀ c, (bd1 G).mulVec (A.mulVec c) = 0)
    (hcard : Nat.card (LinearMap.ker (bd1 G).mulVecLin ⧸
      (LinearMap.range A.mulVecLin).submoduleOf (LinearMap.ker (bd1 G).mulVecLin)) = m)
    (g : F → Edge G) (hg : Function.Injective g) (hT : (Hg G g).IsTree) :
    (A.submatrix g id).det.natAbs = m := by
  classical
  have hrange : ∀ e, ¬ (Hg G g).Adj e.1.1 e.1.2 → ∃ j, g j = e := by
    intro e he
    by_contra h
    simp only [not_exists] at h
    exact he ((Hg_edge G g e).mpr h)
  have hgj : ∀ j, ¬ (Hg G g).Adj (g j).1.1 (g j).1.2 := fun j h =>
    (Hg_edge G g (g j)).mp h j rfl
  -- restriction of cycles to the chosen edges
  let ρ : LinearMap.ker (bd1 G).mulVecLin →ₗ[ℤ] (F → ℤ) :=
    (LinearMap.funLeft ℤ ℤ g).comp (LinearMap.ker (bd1 G).mulVecLin).subtype
  have hρ : ∀ z j, ρ z j = z.1 (g j) := fun z j => rfl
  have hρinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    apply Subtype.ext
    apply acyclic_zero G hT.2 z.1 (LinearMap.mem_ker.mp z.2)
    intro e he
    obtain ⟨j, rfl⟩ := hrange e he
    have h1 := congrFun (LinearMap.mem_ker.mp hz) j
    rwa [hρ] at h1
  have hρsurj : Function.Surjective ρ := by
    intro y
    choose zf hzf1 hzf2 hzf3 using fun j =>
      fund_cycle G (Hg_le G g) hT.1 (g j) (hgj j)
    have hmem : (∑ j, y j • zf j) ∈ LinearMap.ker (bd1 G).mulVecLin := by
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact LinearMap.mem_ker.mpr (hzf1 j)
    refine ⟨⟨_, hmem⟩, ?_⟩
    funext j'
    rw [hρ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j']
    · rw [hzf2 j', mul_one]
    · intro j _ hne
      rw [hzf3 j (g j') (hgj j') (fun h => hne (hg h.symm)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j') h
  let ρe : LinearMap.ker (bd1 G).mulVecLin ≃ₗ[ℤ] (F → ℤ) :=
    LinearEquiv.ofBijective ρ ⟨hρinj, hρsurj⟩
  have hsub : ∀ c j, (A.submatrix g id).mulVec c j = A.mulVec c (g j) := fun c j => rfl
  have hmap : ((LinearMap.range A.mulVecLin).submoduleOf
      (LinearMap.ker (bd1 G).mulVecLin)).map (ρe : _ →ₗ[ℤ] (F → ℤ))
      = LinearMap.range (A.submatrix g id).mulVecLin := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_comap.mp hz : (z : Edge G → ℤ) ∈ LinearMap.range A.mulVecLin)
      refine ⟨c, ?_⟩
      funext j
      show (A.submatrix g id).mulVec c j = z.1 (g j)
      rw [hsub]
      exact congrFun hc (g j)
    · rintro ⟨c, rfl⟩
      refine ⟨⟨A.mulVec c, LinearMap.mem_ker.mpr (hA c)⟩, ?_, ?_⟩
      · exact Submodule.mem_comap.mpr ⟨c, rfl⟩
      · funext j
        rfl
  have hcard2 : Nat.card ((F → ℤ) ⧸ LinearMap.range (A.submatrix g id).mulVecLin) = m := by
    rw [← hcard]
    exact (Nat.card_congr (Submodule.Quotient.equiv _ _ ρe hmap).toEquiv).symm
  have hinj' : Function.Injective (A.submatrix g id).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    apply hinjA
    have h1 : ρ ⟨A.mulVec c, LinearMap.mem_ker.mpr (hA c)⟩ = 0 := by
      funext j
      exact congrFun (LinearMap.mem_ker.mp hc) j
    have h2 := hρinj (h1.trans (map_zero ρ).symm)
    exact congrArg Subtype.val h2
  have h3 := Submodule.natAbs_det_equiv (LinearMap.range (A.submatrix g id).mulVecLin)
    (LinearEquiv.ofInjective (A.submatrix g id).mulVecLin hinj')
  rw [hcard2] at h3
  rw [← h3, ← LinearMap.det_toLin', Matrix.toLin'_apply']
  rfl

/-- From the order of the quotient: `m` times a cycle is a boundary. -/
lemma hQ1_of_card
    (hcard : Nat.card (LinearMap.ker (bd1 G).mulVecLin ⧸
      (LinearMap.range A.mulVecLin).submoduleOf (LinearMap.ker (bd1 G).mulVecLin)) = m)
    (z : Edge G → ℤ) (hz : (bd1 G).mulVec z = 0) : ∃ c, A.mulVec c = (m : ℤ) • z := by
  have h1 : (m : ℤ) • (Submodule.Quotient.mk (⟨z, LinearMap.mem_ker.mpr hz⟩ :
      LinearMap.ker (bd1 G).mulVecLin) : LinearMap.ker (bd1 G).mulVecLin ⧸
      (LinearMap.range A.mulVecLin).submoduleOf (LinearMap.ker (bd1 G).mulVecLin)) = 0 := by
    rw [natCast_zsmul, ← hcard]
    exact card_nsmul_eq_zero'
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨c, hc⟩ := (Submodule.mem_comap.mp h1 :
    (((m : ℤ) • (⟨z, LinearMap.mem_ker.mpr hz⟩ : LinearMap.ker (bd1 G).mulVecLin) :
      LinearMap.ker (bd1 G).mulVecLin) : Edge G → ℤ) ∈ LinearMap.range A.mulVecLin)
  exact ⟨c, hc⟩

open Classical in
/-- Every spanning tree leaves out exactly as many edges as `A` has columns. -/
lemma card_eq_of_tree (hm : 0 < m) (hinjA : ∀ c, A.mulVec c = 0 → c = 0)
    (hA : ∀ c, (bd1 G).mulVec (A.mulVec c) = 0)
    (hQ1 : ∀ z, (bd1 G).mulVec z = 0 → ∃ c, A.mulVec c = (m : ℤ) • z)
    {H : SimpleGraph (Fin n)} (hH : H ≤ G) (hT : H.IsTree) :
    Fintype.card F = Fintype.card {e : Edge G // ¬ H.Adj e.1.1 e.1.2} := by
  classical
  apply le_antisymm
  · apply card_le_of_injective (R := ℤ)
      (A.submatrix (Subtype.val : {e : Edge G // ¬ H.Adj e.1.1 e.1.2} → Edge G) id).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    apply hinjA
    apply acyclic_zero G hT.2 _ (hA c)
    intro e he
    exact congrFun (LinearMap.mem_ker.mp hc) ⟨e, he⟩
  · choose zf hzf1 hzf2 hzf3 using fun s : {e : Edge G // ¬ H.Adj e.1.1 e.1.2} =>
      fund_cycle G hH hT.1 s.1 s.2
    choose cf hcf using fun s => hQ1 (zf s) (hzf1 s)
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    apply card_le_of_surjective (R := ℚ)
      (Matrix.of fun (s : {e : Edge G // ¬ H.Adj e.1.1 e.1.2}) (j : F) => (A s.1 j : ℚ)).mulVecLin
    intro y
    refine ⟨fun j => ∑ s, y s * ((cf s j : ℚ) / m), ?_⟩
    funext s'
    show ∑ j, (A s'.1 j : ℚ) * ∑ s, y s * ((cf s j : ℚ) / m) = y s'
    have h1 : ∀ s, ∑ j, (A s'.1 j : ℚ) * (cf s j : ℚ) = (m : ℚ) * (zf s s'.1 : ℚ) := by
      intro s
      have h2 := congrFun (hcf s) s'.1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
      exact_mod_cast h2
    have h3 : ∑ j, (A s'.1 j : ℚ) * ∑ s, y s * ((cf s j : ℚ) / m)
        = ∑ s, y s * ((∑ j, (A s'.1 j : ℚ) * (cf s j : ℚ)) / m) := by
      simp only [Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h3]
    simp only [h1]
    rw [Finset.sum_eq_single s']
    · rw [hzf2 s', Int.cast_one, mul_one, div_self hm', mul_one]
    · intro s _ hne
      rw [hzf3 s s'.1 s'.2 (fun h => hne (Subtype.ext h).symm)]
      simp
    · intro h
      exact absurd (Finset.mem_univ s') h

/-- For a spanning tree `H`, the choices `g` of distinct edges with `Hg G g = H` number
`(card F)!`. -/
lemma fiber_card (hm : 0 < m) (hinjA : ∀ c, A.mulVec c = 0 → c = 0)
    (hA : ∀ c, (bd1 G).mulVec (A.mulVec c) = 0)
    (hQ1 : ∀ z, (bd1 G).mulVec z = 0 → ∃ c, A.mulVec c = (m : ℤ) • z)
    {H : SimpleGraph (Fin n)} (hH : H ≤ G) (hT : H.IsTree) :
    Nat.card {g : F → Edge G // Function.Injective g ∧ Hg G g = H} = (Fintype.card F).factorial := by
  classical
  have hc := card_eq_of_tree hm hinjA hA hQ1 hH hT
  let σ : F ≃ {e : Edge G // ¬ H.Adj e.1.1 e.1.2} := Fintype.equivOfCardEq hc
  have key : Perm F ≃ {g : F → Edge G // Function.Injective g ∧ Hg G g = H} := by
    refine Equiv.ofBijective (fun π => ⟨fun j => (σ (π j)).1, ?_, ?_⟩) ⟨?_, ?_⟩
    · exact Subtype.val_injective.comp (σ.injective.comp π.injective)
    · ext u v
      rw [Hg_adj]
      constructor
      · rintro ⟨hG', hall⟩
        by_contra hnot
        rcases lt_or_gt_of_ne hG'.ne with hlt | hlt
        · have h1 := (hall (π.symm (σ.symm ⟨⟨(u, v), hlt, hG'⟩, hnot⟩))).1
          simp at h1
        · have h1 := (hall (π.symm (σ.symm ⟨⟨(v, u), hlt, hG'.symm⟩, fun h => hnot h.symm⟩))).2
          simp at h1
      · intro hadj
        refine ⟨hH hadj, fun j => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
        · have h2 := (σ (π j)).2
          rw [h1] at h2
          exact h2 hadj
        · have h2 := (σ (π j)).2
          rw [h1] at h2
          exact h2 hadj.symm
    · intro π π' h
      ext j
      have h1 := congrFun (congrArg Subtype.val h) j
      exact π.injective.eq_iff.mp (by
        apply π.injective.eq_iff.mpr
        exact σ.injective (Subtype.ext h1))
    · rintro ⟨g, hg, hHg⟩
      have hgj : ∀ j, ¬ H.Adj (g j).1.1 (g j).1.2 := by
        intro j h
        rw [← hHg] at h
        exact (Hg_edge G g (g j)).mp h j rfl
      have hτ : Function.Injective (fun j => σ.symm ⟨g j, hgj j⟩) := by
        intro j j' h
        exact hg (congrArg Subtype.val (σ.symm.injective h))
      refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hτ), ?_⟩
      apply Subtype.ext
      funext j
      simp
  rw [← Nat.card_congr key, Nat.card_eq_fintype_card, Fintype.card_perm]

end core

section cauchy_binet
variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq F]

lemma cb1 (A : Matrix E F ℤ) :
    (A.transpose * A).det = ∑ g : F → E, (∏ j, A (g j) j) * (A.submatrix g id).det := by
  rw [Matrix.det_apply']
  have h1 : ∀ σ : Perm F, ∏ i, (A.transpose * A) (σ i) i
      = ∑ g : F → E, ∏ i, (A (g i) (σ i) * A (g i) i) := by
    intro σ
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Finset.prod_mul_distrib]
  ring

lemma cb2 (A : Matrix E F ℤ) :
    ((Fintype.card F).factorial : ℤ) * (A.transpose * A).det
      = ∑ g : F → E, (A.submatrix g id).det ^ 2 := by
  have h1 : ∀ π : Perm F, (A.transpose * A).det
      = ∑ g : F → E, (∏ j, A (g (π j)) j) * (Perm.sign π * (A.submatrix g id).det) := by
    intro π
    rw [cb1]
    rw [← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl E))]
    apply Finset.sum_congr rfl
    intro g _
    have e : (Equiv.arrowCongr π.symm (Equiv.refl E)) g = g ∘ π := by
      funext j; simp [Equiv.arrowCongr]
    rw [e]
    have e2 : A.submatrix (g ∘ π) id = (A.submatrix g id).submatrix π id := by
      ext i j; simp
    rw [e2, Matrix.det_permute]
    simp
  have h2 : ∑ π : Perm F, (A.transpose * A).det
      = ∑ g : F → E, (A.submatrix g id).det ^ 2 := by
    rw [Finset.sum_congr rfl (fun π _ => h1 π)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [sq]
    nth_rewrite 2 [Matrix.det_apply']
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π _
    simp only [Matrix.submatrix_apply, id, Int.cast_id]
    ring
  rw [← h2]
  simp [Finset.card_univ, Fintype.card_perm]

end cauchy_binet

section final
variable {n : ℕ} {G : SimpleGraph (Fin n)} {F : Type} [Fintype F] [DecidableEq F]
  {A : Matrix (Edge G) F ℤ} {m : ℕ}

theorem core_main (hG : G.Connected) (hm : 0 < m) (hinjA : ∀ c, A.mulVec c = 0 → c = 0)
    (hA : ∀ c, (bd1 G).mulVec (A.mulVec c) = 0)
    (hcard : Nat.card (LinearMap.ker (bd1 G).mulVecLin ⧸
      (LinearMap.range A.mulVecLin).submoduleOf (LinearMap.ker (bd1 G).mulVecLin)) = m) :
    (A.transpose * A).det
      = (m : ℤ) ^ 2 * (Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} : ℤ) := by
  classical
  have hQ1 := fun z hz => hQ1_of_card (A := A) hcard z hz
  have hcb := cb2 A
  have hterm : ∀ g : F → Edge G, (A.submatrix g id).det ^ 2
      = if (Function.Injective g ∧ (Hg G g).IsTree) then (m : ℤ) ^ 2 else 0 := by
    intro g
    split_ifs with hP
    · have h1 := det_of_tree hinjA hA hcard g hP.1 hP.2
      rw [← h1, sq, sq, Int.natAbs_mul_self']
    · by_contra hne
      exact hP (tree_of_det hG hm hA hQ1 g (fun h0 => hne (by rw [h0]; norm_num)))
  have hcount : Nat.card {g : F → Edge G // Function.Injective g ∧ (Hg G g).IsTree}
      = Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree}
        * (Fintype.card F).factorial := by
    haveI : Fintype {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} := Fintype.ofFinite _
    let f : {g : F → Edge G // Function.Injective g ∧ (Hg G g).IsTree} →
        {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} :=
      fun g => ⟨Hg G g.1, Hg_le G g.1, g.2.2⟩
    have e2 : ∀ H : {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree},
        {x : {g : F → Edge G // Function.Injective g ∧ (Hg G g).IsTree} // f x = H} ≃
          {g : F → Edge G // Function.Injective g ∧ Hg G g = H.1} := fun H =>
      { toFun := fun x => ⟨x.1.1, x.1.2.1, congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1, by rw [y.2.2]; exact H.2.2⟩, Subtype.ext y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    have hf : ∀ H : {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree},
        Nat.card {x : {g : F → Edge G // Function.Injective g ∧ (Hg G g).IsTree} // f x = H}
          = (Fintype.card F).factorial :=
      fun H => (Nat.card_congr (e2 H)).trans (fiber_card hm hinjA hA hQ1 H.2.1 H.2.2)
    simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hsum : ∑ g : F → Edge G, (A.submatrix g id).det ^ 2
      = (m : ℤ) ^ 2 * (Nat.card {g : F → Edge G // Function.Injective g ∧ (Hg G g).IsTree} : ℤ) := by
    simp only [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, hcount] at hcb
  have hf : ((Fintype.card F).factorial : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hf
  rw [hcb]
  push_cast
  ring

lemma sum_ind (G : SimpleGraph (Fin n)) (f : Edge G → ℤ) (p : Fin n × Fin n)
    (hp : p.1 < p.2 ∧ G.Adj p.1 p.2) :
    ∑ e : Edge G, f e * (if e.1 = p then 1 else 0) = f ⟨p, hp⟩ := by
  rw [Finset.sum_eq_single (⟨p, hp⟩ : Edge G)]
  · simp
  · intro e _ hne
    rw [if_neg (fun h => hne (Subtype.ext h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma bd_bd (G : SimpleGraph (Fin n)) (K : Finset (Tri G)) : bd1 G * bd2 G K = 0 := by
  ext v t
  obtain ⟨⟨⟨i, j, k⟩, hij, hjk, aij, ajk, aik⟩, ht⟩ := t
  simp only [Matrix.mul_apply, bd2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Matrix.zero_apply]
  rw [sum_ind G _ (j, k) ⟨hjk, ajk⟩, sum_ind G _ (i, k) ⟨hij.trans hjk, aik⟩,
    sum_ind G _ (i, j) ⟨hij, aij⟩]
  simp only [bd1]
  ring

end final

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (K : Finset (Tri G)) (m : ℕ),
    G.Connected → 0 < m →
    (∀ c : K → ℤ, (bd2 G K).mulVec c = 0 → c = 0) →
    Nonempty ((cycles G ⧸ (boundaries G K).submoduleOf (cycles G)) ≃+ ZMod m) →
    ((bd2 G K).transpose * bd2 G K).det
      = (m : ℤ) ^ 2 * (Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} : ℤ) := by
  intro n G K m hG hm hinj hq
  obtain ⟨φ⟩ := hq
  have hA : ∀ c, (bd1 G).mulVec ((bd2 G K).mulVec c) = 0 := by
    intro c
    rw [Matrix.mulVec_mulVec, bd_bd, Matrix.zero_mulVec]
  have hcard : Nat.card (LinearMap.ker (bd1 G).mulVecLin ⧸
      (LinearMap.range (bd2 G K).mulVecLin).submoduleOf (LinearMap.ker (bd1 G).mulVecLin)) = m := by
    have h1 := Nat.card_congr φ.toEquiv
    rw [Nat.card_zmod] at h1
    exact h1
  exact core_main hG hm hinj hA hcard

end OMA.P_mo_301361_c2

theorem OMA.solution : type_of% @OMA.S_mo_301361_c2.main := OMA.P_mo_301361_c2.main
