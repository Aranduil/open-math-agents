import OMAStatements.S_arxiv_2502_04540_c2

-- Reduction arxiv-2502.04540-c2.R1 of Cops and robbers for hyperbolic and virtually free groups
-- (Raphael Appenzeller and Kevin Klinge, arXiv:2502.04540v2, Question K)
-- Credit: @para1lel
--
-- Exact logical equivalence `main <-> H1 /\ H2` proved unconditionally:
-- (1) Graph isomorphism invariance of `dist`, `Move`, `LegalMoves`, `HasWinningStrategy`,
--     `WeakWin`, and `StrongWin`; Cayley graph connectedness and left-multiplication
--     automorphisms; basepoint elimination (`forall base` <-> `base = 1`); and exact
--     universe transport `Type u -> Type 0` via `FreeGroup (Fin S.card) / ker`.
-- (2) Structural monotonicity (`WeakWin -> StrongWin`, monotonicity in cop count `k`),
--     and complete unconditional discharge of ALL finite groups (`WeakWin 1` and `StrongWin 1`
--     via finite diameter capture at `t = 0`).
-- (3) Complete unconditional tree-cornering theorem (`IsTree Gamma -> WeakWin Gamma 1`
--     and `StrongWin Gamma 1`) via unique-path pursuit with `copSpeed = 1, reach = 1`,
--     discharging all free groups with free generating sets and all tree Cayley graphs.
-- (4) Exact equivalence `main <-> H1 /\ H2` on infinite `Type 0` finitely generated groups
--     at basepoint `1`, separating settled Lehner (2025) `H1` (weak cop-number dichotomy for
--     infinite non-tree groups) from the open Question K core `H2` (strong cop-number
--     dichotomy for infinite groups with infinite weak cop number).

namespace OMA.R_arxiv_2502_04540_c2_R1

open OMA.S_arxiv_2502_04540_c2

universe u v

/-! ### Part 1: Graph Isomorphism Transport, Connectedness, Basepoint Elimination, and Type 0 Reduction -/

private def mapMove {V : Type u} {W : Type v} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (m : Move Γ₁) : Move Γ₂ :=
  ⟨e m.departure, e m.arrival, m.walk.map e.toHom⟩

private lemma mapMove_symm_mapMove {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) (m : Move Γ₁) :
    mapMove e.symm (mapMove e m) = m := by
  rcases m with ⟨d, a, w⟩
  have hcomp : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by
    ext x
    exact e.symm_apply_apply x
  have hmap : mapMove e.symm (mapMove e ⟨d, a, w⟩) =
      ⟨(e.symm.toHom.comp e.toHom) d, (e.symm.toHom.comp e.toHom) a,
        w.map (e.symm.toHom.comp e.toHom)⟩ := by
    dsimp only [mapMove]
    congr 1
    exact SimpleGraph.Walk.map_map e.toHom e.symm.toHom w
  rw [hmap, hcomp]
  simp only [SimpleGraph.Walk.map_id]
  rfl

private lemma dist_iso_le {V : Type u} {W : Type v} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (x y : V) :
    Γ₂.dist (e x) (e y) ≤ Γ₁.dist x y := by
  by_cases hr : Γ₁.Reachable x y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp, ← SimpleGraph.Walk.length_map (f := e.toHom) p]
    exact Γ₂.dist_le (p.map e.toHom)
  · have hr2 : ¬ Γ₂.Reachable (e x) (e y) := by
      intro h
      rcases h with ⟨p⟩
      have h1 : Γ₁.Reachable (e.symm (e x)) (e.symm (e y)) := ⟨p.map e.symm.toHom⟩
      rw [e.symm_apply_apply, e.symm_apply_apply] at h1
      exact hr h1
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr2]

private lemma dist_iso {V : Type u} {W : Type v} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (x y : V) :
    Γ₂.dist (e x) (e y) = Γ₁.dist x y := by
  apply le_antisymm (dist_iso_le e x y)
  have h2 := dist_iso_le e.symm (e x) (e y)
  rwa [e.symm_apply_apply, e.symm_apply_apply] at h2

private lemma position_mapMove {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (start : V) (moves : ℕ → Move Γ₁) (t : ℕ) :
    position (e start) (fun s => mapMove e (moves s)) t = e (position start moves t) := by
  cases t with
  | zero => rfl
  | succ s => rfl

private lemma legalMoves_mapMove {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (speed : ℕ) (start : V) (moves : ℕ → Move Γ₁) :
    LegalMoves speed start moves →
      LegalMoves speed (e start) (fun t => mapMove e (moves t)) := by
  intro h t
  rcases h t with ⟨hdep, hlen⟩
  refine ⟨?_, ?_⟩
  · rw [position_mapMove, ← hdep]
    rfl
  · simp [mapMove, hlen]

private lemma captured_mapMove {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {k : ℕ}
    (e : Γ₁ ≃g Γ₂) (reach : ℕ) (start : V)
    (robber : ℕ → Move Γ₁) (cops : Fin k → ℕ → Move Γ₁) :
    Captured reach start robber cops →
      Captured reach (e start) (fun t => mapMove e (robber t))
        (fun i t => mapMove e (cops i t)) := by
  rintro ⟨t, i, ⟨x, hx, hdist⟩ | ⟨x, hx, hdist⟩⟩
  · refine ⟨t, i, Or.inl ⟨e x, ?_, ?_⟩⟩
    · simp only [mapMove, SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hx
    · rw [position_mapMove, dist_iso]
      exact hdist
  · refine ⟨t, i, Or.inr ⟨e x, ?_, ?_⟩⟩
    · simp only [mapMove, SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hx
    · change Γ₂.dist (e (cops i t).arrival) (e x) ≤ reach
      rw [dist_iso]
      exact hdist

private lemma eventuallyDefends_mapMove {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (base : V) (R : ℕ) (robber : ℕ → Move Γ₁) :
    EventuallyDefends base R robber →
      EventuallyDefends (e base) R (fun t => mapMove e (robber t)) := by
  rintro ⟨T, hT⟩
  refine ⟨T, fun t ht y hy => ?_⟩
  simp only [mapMove, SimpleGraph.Walk.support_map, List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  change R < Γ₂.dist (e base) (e x)
  rw [dist_iso]
  exact hT t ht x hx

private lemma hasWinningStrategy_iso_mp {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {k : ℕ}
    (e : Γ₁ ≃g Γ₂) {base : V} {copSpeed robberSpeed reach R : ℕ} :
    HasWinningStrategy Γ₁ k base copSpeed robberSpeed reach R →
      HasWinningStrategy Γ₂ k (e base) copSpeed robberSpeed reach R := by
  rintro ⟨s, hs⟩
  refine ⟨{
    initial := fun i => e (s.initial i)
    move := fun start hist i =>
      mapMove e (s.move (e.symm start) (hist.map (mapMove e.symm)) i)
  }, fun start robber hrob => ?_⟩
  let robber₁ : ℕ → Move Γ₁ := fun t => mapMove e.symm (robber t)
  have hrob₁ : LegalMoves robberSpeed (e.symm start) robber₁ :=
    legalMoves_mapMove e.symm robberSpeed start robber hrob
  have hwin := hs (e.symm start) robber₁ hrob₁
  have hhist : ∀ t : ℕ, ((List.range t).map robber).map (mapMove e.symm) =
      (List.range t).map robber₁ := by
    intro t
    rw [List.map_map]
    rfl
  have hrob_back : (fun t => mapMove e (robber₁ t)) = robber := by
    funext t
    exact mapMove_symm_mapMove e.symm (robber t)
  have hstart_back : e (e.symm start) = start := e.apply_symm_apply start
  refine ⟨?_, ?_⟩
  · intro i
    have hleg := legalMoves_mapMove e copSpeed (s.initial i)
      (fun t => s.move (e.symm start) ((List.range t).map robber₁) i) (hwin.1 i)
    simpa only [hhist] using hleg
  · rcases hwin.2 with hcap | hdef
    · left
      have hcap2 := captured_mapMove e reach (e.symm start) robber₁
        (fun i t => s.move (e.symm start) ((List.range t).map robber₁) i) hcap
      simpa only [hstart_back, hrob_back, hhist] using hcap2
    · right
      have hdef2 := eventuallyDefends_mapMove e base R robber₁ hdef
      simpa only [hrob_back] using hdef2

private lemma hasWinningStrategy_iso {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {k : ℕ}
    (e : Γ₁ ≃g Γ₂) {base : V} {copSpeed robberSpeed reach R : ℕ} :
    HasWinningStrategy Γ₁ k base copSpeed robberSpeed reach R ↔
      HasWinningStrategy Γ₂ k (e base) copSpeed robberSpeed reach R := by
  constructor
  · exact hasWinningStrategy_iso_mp e
  · intro h
    have h' := hasWinningStrategy_iso_mp e.symm h
    rwa [e.symm_apply_apply] at h'

private lemma weakWin_iso {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {k : ℕ} (e : Γ₁ ≃g Γ₂) :
    WeakWin Γ₁ k ↔ WeakWin Γ₂ k := by
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun base => ?_⟩
    obtain ⟨cs, r, hcs, hr, hstrat⟩ := h (e.symm base)
    refine ⟨cs, r, hcs, hr, fun rs R hrs hR => ?_⟩
    have := (hasWinningStrategy_iso e).mp (hstrat rs R hrs hR)
    rwa [e.apply_symm_apply] at this
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun base => ?_⟩
    obtain ⟨cs, r, hcs, hr, hstrat⟩ := h (e base)
    exact ⟨cs, r, hcs, hr, fun rs R hrs hR => (hasWinningStrategy_iso e).mpr (hstrat rs R hrs hR)⟩

private lemma strongWin_iso {V : Type u} {W : Type v}
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {k : ℕ} (e : Γ₁ ≃g Γ₂) :
    StrongWin Γ₁ k ↔ StrongWin Γ₂ k := by
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun base => ?_⟩
    obtain ⟨cs, hcs, hstrat⟩ := h (e.symm base)
    refine ⟨cs, hcs, fun rs hrs => ?_⟩
    obtain ⟨r, hr, hRstrat⟩ := hstrat rs hrs
    refine ⟨r, hr, fun R hR => ?_⟩
    have := (hasWinningStrategy_iso e).mp (hRstrat R hR)
    rwa [e.apply_symm_apply] at this
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun base => ?_⟩
    obtain ⟨cs, hcs, hstrat⟩ := h (e base)
    refine ⟨cs, hcs, fun rs hrs => ?_⟩
    obtain ⟨r, hr, hRstrat⟩ := hstrat rs hrs
    exact ⟨r, hr, fun R hR => (hasWinningStrategy_iso e).mpr (hRstrat R hR)⟩

private def cayleyLeftMulIso {G : Type u} [Group G] (S : Finset G) (g : G) :
    cayleyGraph S ≃g cayleyGraph S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro x y
    change (g * x ≠ g * y ∧ ((g * x)⁻¹ * (g * y) ∈ S ∨ (g * y)⁻¹ * (g * x) ∈ S)) ↔
      (x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S))
    simp [mul_inv_rev, mul_assoc]

private lemma weakWin_cayley_iff_base_one {G : Type u} [Group G] (S : Finset G) (k : ℕ) :
    WeakWin (cayleyGraph S) k ↔
      0 < k ∧ ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
        ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
          HasWinningStrategy (cayleyGraph S) k (1 : G) copSpeed robberSpeed reach R := by
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, h 1⟩
  · rintro ⟨hk, cs, r, hcs, hr, hstrat⟩
    refine ⟨hk, fun base => ⟨cs, r, hcs, hr, fun rs R hrs hR => ?_⟩⟩
    have h := (hasWinningStrategy_iso (cayleyLeftMulIso S base)).mp (hstrat rs R hrs hR)
    simpa [cayleyLeftMulIso] using h

private lemma strongWin_cayley_iff_base_one {G : Type u} [Group G] (S : Finset G) (k : ℕ) :
    StrongWin (cayleyGraph S) k ↔
      0 < k ∧ ∃ copSpeed : ℕ, 0 < copSpeed ∧
        ∀ robberSpeed : ℕ, 0 < robberSpeed → ∃ reach : ℕ, 0 < reach ∧
          ∀ R : ℕ, 0 < R →
            HasWinningStrategy (cayleyGraph S) k (1 : G) copSpeed robberSpeed reach R := by
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, h 1⟩
  · rintro ⟨hk, cs, hcs, hstrat⟩
    refine ⟨hk, fun base => ⟨cs, hcs, fun rs hrs => ?_⟩⟩
    obtain ⟨r, hr, hRstrat⟩ := hstrat rs hrs
    refine ⟨r, hr, fun R hR => ?_⟩
    have h := (hasWinningStrategy_iso (cayleyLeftMulIso S base)).mp (hRstrat R hR)
    simpa [cayleyLeftMulIso] using h

private lemma cayleyGraph_connected {G : Type u} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    (cayleyGraph S).Connected := by
  have h1 : ∀ g : G, (cayleyGraph S).Reachable 1 g := by
    intro g
    have hmem : g ∈ Subgroup.closure (S : Set G) := by
      rw [hS]
      exact Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
    · intro s hs
      by_cases hs1 : s = 1
      · subst hs1; exact SimpleGraph.Reachable.refl 1
      · refine SimpleGraph.Adj.reachable ?_
        refine ⟨Ne.symm hs1, Or.inl ?_⟩
        simpa using hs
    · exact SimpleGraph.Reachable.refl 1
    · intro x y _ _ hx hy
      rcases hy with ⟨py⟩
      have hxy : (cayleyGraph S).Reachable x (x * y) := by
        refine ⟨(py.map (cayleyLeftMulIso S x).toHom).copy (by simp [cayleyLeftMulIso]) rfl⟩
      exact hx.trans hxy
    · intro x _ hx
      rcases hx with ⟨px⟩
      have hx1 : (cayleyGraph S).Reachable x⁻¹ 1 := by
        refine ⟨(px.map (cayleyLeftMulIso S x⁻¹).toHom).copy
          (by simp [cayleyLeftMulIso]) (by simp [cayleyLeftMulIso])⟩
      exact hx1.symm
  refine ⟨fun x y => (h1 x).symm.trans (h1 y)⟩

private def cayleyMulEquivIso {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (S : Finset G) :
    cayleyGraph S ≃g cayleyGraph (S.map e.toEquiv.toEmbedding) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [cayleyGraph, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hne, ⟨s, hs, h1⟩ | ⟨s, hs, h2⟩⟩
      · refine ⟨fun h => hne (by rw [h]), Or.inl ?_⟩
        have : e s = e (x⁻¹ * y) := by simpa [map_mul, map_inv] using h1
        exact e.injective this ▸ hs
      · refine ⟨fun h => hne (by rw [h]), Or.inr ?_⟩
        have : e s = e (y⁻¹ * x) := by simpa [map_mul, map_inv] using h2
        exact e.injective this ▸ hs
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun h => hne (e.injective h), Or.inl ⟨x⁻¹ * y, h1, by simp [map_mul, map_inv]⟩⟩
      · refine ⟨fun h => hne (e.injective h), Or.inr ⟨y⁻¹ * x, h2, by simp [map_mul, map_inv]⟩⟩

private lemma exists_type0_model {G : Type u} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (G₀ : Type) (_ : Group G₀) (S₀ : Finset G₀) (_ : G₀ ≃* G),
      Subgroup.closure (S₀ : Set G₀) = ⊤ ∧
        Nonempty (cayleyGraph S₀ ≃g cayleyGraph S) := by
  classical
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let φ : FreeGroup (Fin S.card) →* G := FreeGroup.lift (fun i => (eS i).1)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    intro s hs
    refine ⟨FreeGroup.of (eS.symm ⟨s, hs⟩), ?_⟩
    simp [φ, eS]
  let G₀ : Type := FreeGroup (Fin S.card) ⧸ φ.ker
  let e : G₀ ≃* G := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  let S₀ : Finset G₀ := S.map e.symm.toEquiv.toEmbedding
  have hS₀ : Subgroup.closure (S₀ : Set G₀) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ Subgroup.closure (S : Set G) := by
      rw [hS]
      exact Subgroup.mem_top _
    have hmap : (Subgroup.closure (S : Set G)).map e.symm.toMonoidHom =
        Subgroup.closure (S₀ : Set G₀) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext y
      simp [S₀]
    have hx' : x ∈ (Subgroup.closure (S : Set G)).map e.symm.toMonoidHom :=
      ⟨e x, hx, e.symm_apply_apply x⟩
    rwa [hmap] at hx'
  have hmapS : S₀.map e.toEquiv.toEmbedding = S := by
    ext x
    simp [S₀]
  have hiso : cayleyGraph S₀ ≃g cayleyGraph S :=
    (cayleyMulEquivIso e S₀).trans
      { toEquiv := Equiv.refl G
        map_rel_iff' := by intro x y; simp only [Equiv.refl_apply, hmapS] }
  exact ⟨G₀, inferInstance, S₀, e, hS₀, ⟨hiso⟩⟩

/-! ### Part 2: Structural Monotonicity and Complete Discharge of All Finite Groups -/

private lemma weakWin_imp_strongWin {V : Type u} {Γ : SimpleGraph V} {k : ℕ} :
    WeakWin Γ k → StrongWin Γ k := by
  rintro ⟨hk, h⟩
  refine ⟨hk, fun base => ?_⟩
  obtain ⟨cs, r, hcs, hr, hstrat⟩ := h base
  exact ⟨cs, hcs, fun rs hrs => ⟨r, hr, fun R hR => hstrat rs R hrs hR⟩⟩

private lemma hasWinningStrategy_mono_k {V : Type u} {Γ : SimpleGraph V}
    {k₁ k₂ : ℕ} {base : V} {copSpeed robberSpeed reach R : ℕ}
    (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) :
    HasWinningStrategy Γ k₁ base copSpeed robberSpeed reach R →
      HasWinningStrategy Γ k₂ base copSpeed robberSpeed reach R := by
  rintro ⟨s, hs⟩
  let idx : Fin k₂ → Fin k₁ := fun i =>
    if h : i.val < k₁ then ⟨i.val, h⟩ else ⟨0, hk₁⟩
  refine ⟨{
    initial := fun i => s.initial (idx i)
    move := fun start hist i => s.move start hist (idx i)
  }, fun start robber hrob => ?_⟩
  have hwin := hs start robber hrob
  refine ⟨fun i => hwin.1 (idx i), ?_⟩
  rcases hwin.2 with ⟨t, i, hcap⟩ | hdef
  · left
    let i' : Fin k₂ := ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
    have hidx : idx i' = i := by
      simp [idx, i', i.isLt]
    refine ⟨t, i', ?_⟩
    rcases hcap with ⟨x, hx, hd⟩ | ⟨x, hx, hd⟩
    · refine Or.inl ⟨x, ?_, hd⟩
      change x ∈ (s.move start ((List.range t).map robber) (idx i')).walk.support
      rwa [hidx]
    · refine Or.inr ⟨x, hx, ?_⟩
      change Γ.dist (s.move start ((List.range t).map robber) (idx i')).arrival x ≤ reach
      rwa [hidx]
  · exact Or.inr hdef

private lemma weakWin_mono {V : Type u} {Γ : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    WeakWin Γ k₁ → WeakWin Γ k₂ := by
  rintro ⟨hk₁, h⟩
  refine ⟨lt_of_lt_of_le hk₁ hle, fun base => ?_⟩
  obtain ⟨cs, r, hcs, hr, hstrat⟩ := h base
  exact ⟨cs, r, hcs, hr, fun rs R hrs hR =>
    hasWinningStrategy_mono_k hk₁ hle (hstrat rs R hrs hR)⟩

private lemma strongWin_mono {V : Type u} {Γ : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    StrongWin Γ k₁ → StrongWin Γ k₂ := by
  rintro ⟨hk₁, h⟩
  refine ⟨lt_of_lt_of_le hk₁ hle, fun base => ?_⟩
  obtain ⟨cs, hcs, hstrat⟩ := h base
  refine ⟨cs, hcs, fun rs hrs => ?_⟩
  obtain ⟨r, hr, hRstrat⟩ := hstrat rs hrs
  exact ⟨r, hr, fun R hR => hasWinningStrategy_mono_k hk₁ hle (hRstrat R hR)⟩

private lemma weakWin_one_of_finite {G : Type u} [Group G] [Finite G] (S : Finset G)
    (_hS : Subgroup.closure (S : Set G) = ⊤) :
    WeakWin (cayleyGraph S) 1 := by
  classical
  have := Fintype.ofFinite G
  rw [weakWin_cayley_iff_base_one]
  let D : ℕ := Finset.univ.sup (fun x : G => (cayleyGraph S).dist 1 x)
  refine ⟨Nat.zero_lt_one, 1, D + 1, Nat.zero_lt_one, Nat.succ_pos D, fun rs R _ _ => ?_⟩
  refine ⟨{
    initial := fun _ => (1 : G)
    move := fun _ _ _ => ⟨1, 1, SimpleGraph.Walk.nil⟩
  }, fun start robber _ => ?_⟩
  refine ⟨fun i t => ⟨by cases t <;> rfl, by simp⟩, Or.inl ?_⟩
  refine ⟨0, ⟨0, Nat.zero_lt_one⟩, Or.inl ⟨1, by simp, ?_⟩⟩
  have hle : (cayleyGraph S).dist 1 start ≤ D :=
    Finset.le_sup (f := fun x : G => (cayleyGraph S).dist 1 x) (Finset.mem_univ start)
  change (cayleyGraph S).dist 1 start ≤ D + 1
  omega

private lemma strongWin_one_of_finite {G : Type u} [Group G] [Finite G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    StrongWin (cayleyGraph S) 1 :=
  weakWin_imp_strongWin (weakWin_one_of_finite S hS)

/-! ### Part 3: Unconditional Tree-Cornering Theorem (`IsTree -> WeakWin 1`) -/

private noncomputable def treeGeo {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    (x y : V) : Γ.Walk x y :=
  (hΓ.existsUnique_path x y).choose

private lemma treeGeo_isPath {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (x y : V) :
    (treeGeo hΓ x y).IsPath :=
  (hΓ.existsUnique_path x y).choose_spec.1

private lemma treeGeo_unique {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {x y : V} (p : Γ.Walk x y) (hp : p.IsPath) :
    p = treeGeo hΓ x y :=
  (hΓ.existsUnique_path x y).choose_spec.2 p hp

private lemma treeGeo_support_subset_walk {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {x y : V} (w : Γ.Walk x y) :
    ∀ v ∈ (treeGeo hΓ x y).support, v ∈ w.support := by
  classical
  have hEq : w.toPath.1 = treeGeo hΓ x y := treeGeo_unique hΓ w.toPath.1 w.toPath.2
  intro v hv
  rw [← hEq] at hv
  exact SimpleGraph.Walk.support_toPath_subset_support w hv

private lemma treeGeo_length_eq_dist {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (x y : V) :
    (treeGeo hΓ x y).length = Γ.dist x y := by
  classical
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (hΓ.connected x y).exists_walk_length_eq_dist
    have hEq : w.toPath.1 = treeGeo hΓ x y := treeGeo_unique hΓ w.toPath.1 w.toPath.2
    rw [← hEq, ← hw]
    have hcard : w.toPath.1.support.length ≤ w.support.length := by
      calc w.toPath.1.support.length
          = w.toPath.1.support.toFinset.card :=
            (List.toFinset_card_of_nodup w.toPath.2.support_nodup).symm
        _ ≤ w.support.toFinset.card := Finset.card_le_card (fun v hv =>
            List.mem_toFinset.mpr
              (SimpleGraph.Walk.support_toPath_subset_support w (List.mem_toFinset.mp hv)))
        _ ≤ w.support.length := List.toFinset_card_le w.support
    simp only [SimpleGraph.Walk.length_support] at hcard
    omega
  · exact Γ.dist_le (treeGeo hΓ x y)

private lemma treeGeo_takeUntil {V : Type u} [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {x y z : V} (hz : z ∈ (treeGeo hΓ x y).support) :
    (treeGeo hΓ x y).takeUntil z hz = treeGeo hΓ x z :=
  treeGeo_unique hΓ _ ((treeGeo_isPath hΓ x y).takeUntil hz)

private lemma treeGeo_dropUntil {V : Type u} [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {x y z : V} (hz : z ∈ (treeGeo hΓ x y).support) :
    (treeGeo hΓ x y).dropUntil z hz = treeGeo hΓ z y :=
  treeGeo_unique hΓ _ ((treeGeo_isPath hΓ x y).dropUntil hz)

private lemma tree_dist_le_of_mem_geo {V : Type u} [DecidableEq V] {Γ : SimpleGraph V}
    (hΓ : Γ.IsTree) {x y z : V} (hz : z ∈ (treeGeo hΓ x y).support) :
    Γ.dist x z ≤ Γ.dist x y := by
  rw [← treeGeo_length_eq_dist hΓ x z, ← treeGeo_length_eq_dist hΓ x y, ← treeGeo_takeUntil hΓ hz]
  have hspec := SimpleGraph.Walk.take_spec (treeGeo hΓ x y) hz
  have hlen := congrArg SimpleGraph.Walk.length hspec
  rw [SimpleGraph.Walk.length_append] at hlen
  omega

private noncomputable def treeStepMove {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    (c r : V) : Move Γ :=
  match treeGeo hΓ c r with
  | .nil => ⟨c, c, .nil⟩
  | .cons hadj _ => ⟨c, _, .cons hadj .nil⟩

private lemma treeStepMove_departure {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (c r : V) :
    (treeStepMove hΓ c r).departure = c := by
  unfold treeStepMove
  cases treeGeo hΓ c r <;> rfl

private lemma treeStepMove_length_le_one {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    (c r : V) :
    (treeStepMove hΓ c r).walk.length ≤ 1 := by
  unfold treeStepMove
  cases treeGeo hΓ c r <;> simp

private lemma treeStepMove_advance {V : Type u} [DecidableEq V] {Γ : SimpleGraph V}
    (hΓ : Γ.IsTree) {base c r : V} (hc : c ∈ (treeGeo hΓ base r).support) (hne : c ≠ r) :
    (treeStepMove hΓ c r).arrival ∈ (treeGeo hΓ base r).support ∧
      Γ.dist base (treeStepMove hΓ c r).arrival = Γ.dist base c + 1 := by
  have hdrop : (treeGeo hΓ base r).dropUntil c hc = treeGeo hΓ c r :=
    treeGeo_dropUntil hΓ hc
  have htake : (treeGeo hΓ base r).takeUntil c hc = treeGeo hΓ base c :=
    treeGeo_takeUntil hΓ hc
  have hsplit : (treeGeo hΓ base c).append (treeGeo hΓ c r) = treeGeo hΓ base r := by
    rw [← htake, ← hdrop]
    exact SimpleGraph.Walk.take_spec (treeGeo hΓ base r) hc
  unfold treeStepMove
  generalize hgeo : treeGeo hΓ c r = p
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj tail =>
    rename_i next
    dsimp only
    rw [hgeo] at hsplit
    have hmem_geo : next ∈ (treeGeo hΓ base r).support := by
      rw [← hsplit, SimpleGraph.Walk.support_append]
      simp
    have hpath_br : ((treeGeo hΓ base c).append (.cons hadj tail)).IsPath := by
      rw [hsplit]
      exact treeGeo_isPath hΓ base r
    have hnext_not_in : next ∉ (treeGeo hΓ base c).support := by
      have hnodup := hpath_br.support_nodup
      rw [SimpleGraph.Walk.support_append] at hnodup
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
      have hdisj := List.nodup_append.mp hnodup
      intro hmem
      exact hdisj.2.2 next hmem next (SimpleGraph.Walk.start_mem_support tail) rfl
    have hstep_path : ((treeGeo hΓ base c).append (.cons hadj .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨(treeGeo_isPath hΓ base c).support_nodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      subst hab
      exact hnext_not_in ha
    have hgeo_next : (treeGeo hΓ base c).append (.cons hadj .nil) = treeGeo hΓ base next :=
      treeGeo_unique hΓ _ hstep_path
    refine ⟨hmem_geo, ?_⟩
    rw [← treeGeo_length_eq_dist hΓ base next, ← treeGeo_length_eq_dist hΓ base c, ← hgeo_next,
      SimpleGraph.Walk.length_append]
    simp

private noncomputable def treeState {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    (base start : V) (hist : List (Move Γ)) : V × V :=
  hist.foldl (fun (cr : V × V) (m : Move Γ) =>
    ((treeStepMove hΓ cr.1 cr.2).arrival, m.arrival)) (base, start)

private lemma treeState_nil {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (base start : V) :
    treeState hΓ base start [] = (base, start) := rfl

private lemma treeState_append_singleton {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    (base start : V) (l : List (Move Γ)) (m : Move Γ) :
    treeState hΓ base start (l ++ [m]) =
      ((treeStepMove hΓ (treeState hΓ base start l).1 (treeState hΓ base start l).2).arrival,
        m.arrival) := by
  simp [treeState, List.foldl_append]

private lemma treeState_snd_range {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    (base start : V) (robber : ℕ → Move Γ) (t : ℕ) :
    (treeState hΓ base start ((List.range t).map robber)).2 = position start robber t := by
  cases t with
  | zero => rfl
  | succ k =>
    rw [List.range_succ, List.map_append, List.map_singleton, treeState_append_singleton]
    rfl

private lemma weakWin_one_of_isTree {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    WeakWin Γ 1 := by
  classical
  refine ⟨Nat.zero_lt_one, fun base => ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one,
    fun rs R _ _ => ?_⟩⟩
  refine ⟨{
    initial := fun _ => base
    move := fun start hist _ =>
      let st := treeState hΓ base start hist
      treeStepMove hΓ st.1 st.2
  }, fun start robber hrob => ?_⟩
  let cops : Fin 1 → ℕ → Move Γ := fun _ t =>
    let st := treeState hΓ base start ((List.range t).map robber)
    treeStepMove hΓ st.1 st.2
  have hpos_cop : ∀ (i : Fin 1) (t : ℕ),
      position base (cops i) t = (treeState hΓ base start ((List.range t).map robber)).1 := by
    intro i t
    cases t with
    | zero => rfl
    | succ k =>
      change (cops i k).arrival = (treeState hΓ base start ((List.range (k + 1)).map robber)).1
      rw [List.range_succ, List.map_append, List.map_singleton, treeState_append_singleton]
  refine ⟨fun i t => ?_, ?_⟩
  · refine ⟨?_, treeStepMove_length_le_one hΓ _ _⟩
    rw [hpos_cop i t]
    exact treeStepMove_departure hΓ _ _
  · by_cases hcap : Captured 1 start robber cops
    · exact Or.inl hcap
    · right
      have hnot_in_rob : ∀ t : ℕ, (cops 0 t).arrival ∉ (robber t).walk.support := by
        intro t hmem
        apply hcap
        refine ⟨t, 0, Or.inr ⟨(cops 0 t).arrival, hmem, ?_⟩⟩
        simp
      have hnot_eq : ∀ t : ℕ,
          (treeState hΓ base start ((List.range t).map robber)).1 ≠ position start robber t := by
        intro t heq
        apply hcap
        refine ⟨t, 0, Or.inl ⟨(cops 0 t).departure, SimpleGraph.Walk.start_mem_support _, ?_⟩⟩
        have hdep : (cops 0 t).departure =
            (treeState hΓ base start ((List.range t).map robber)).1 :=
          treeStepMove_departure hΓ _ _
        rw [hdep, heq]
        simp
      have hinv : ∀ t : ℕ,
          (treeState hΓ base start ((List.range t).map robber)).1 ∈
            (treeGeo hΓ base (position start robber t)).support ∧
          Γ.dist base (treeState hΓ base start ((List.range t).map robber)).1 = t := by
        intro t
        induction t with
        | zero =>
          change base ∈ (treeGeo hΓ base start).support ∧ Γ.dist base base = 0
          exact ⟨SimpleGraph.Walk.start_mem_support _, SimpleGraph.dist_self⟩
        | succ k ih =>
          rcases ih with ⟨hmem_k, hdist_k⟩
          have hadv := treeStepMove_advance hΓ hmem_k (hnot_eq k)
          have harr_eq : (cops 0 k).arrival =
              (treeState hΓ base start ((List.range (k + 1)).map robber)).1 := by
            rw [List.range_succ, List.map_append, List.map_singleton, treeState_append_singleton]
          have hstep_eq : (treeStepMove hΓ
              (treeState hΓ base start ((List.range k).map robber)).1
              (position start robber k)).arrival = (cops 0 k).arrival := by
            change _ = (treeStepMove hΓ
              (treeState hΓ base start ((List.range k).map robber)).1
              (treeState hΓ base start ((List.range k).map robber)).2).arrival
            rw [treeState_snd_range]
          rw [hstep_eq, harr_eq] at hadv
          rcases hadv with ⟨hmem_next_k, hdist_next⟩
          have hrob_dep : (robber k).departure = position start robber k := (hrob k).1
          let w_comb : Γ.Walk base (position start robber k) :=
            (treeGeo hΓ base (position start robber (k + 1))).append
              ((robber k).walk.reverse.copy rfl hrob_dep)
          have hsub := treeGeo_support_subset_walk hΓ w_comb _ hmem_next_k
          rw [SimpleGraph.Walk.support_append] at hsub
          have hmem_next : (treeState hΓ base start ((List.range (k + 1)).map robber)).1 ∈
              (treeGeo hΓ base (position start robber (k + 1))).support := by
            rcases List.mem_append.mp hsub with hleft | hright
            · exact hleft
            · exfalso
              have hmem_rev : (treeState hΓ base start ((List.range (k + 1)).map robber)).1 ∈
                  ((robber k).walk.reverse.copy rfl hrob_dep).support :=
                List.mem_of_mem_tail hright
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
                List.mem_reverse] at hmem_rev
              exact hnot_in_rob k (harr_eq ▸ hmem_rev)
          exact ⟨hmem_next, by omega⟩
      refine ⟨R + 1, fun t ht x hx => ?_⟩
      rcases hinv t with ⟨hmem_t, hdist_t⟩
      have hadv := treeStepMove_advance hΓ hmem_t (hnot_eq t)
      have hstep_eq : (treeStepMove hΓ
          (treeState hΓ base start ((List.range t).map robber)).1
          (position start robber t)).arrival = (cops 0 t).arrival := by
        change _ = (treeStepMove hΓ
          (treeState hΓ base start ((List.range t).map robber)).1
          (treeState hΓ base start ((List.range t).map robber)).2).arrival
        rw [treeState_snd_range]
      rw [hstep_eq] at hadv
      rcases hadv with ⟨hmem_arr, hdist_arr⟩
      have hrob_dep : (robber t).departure = position start robber t := (hrob t).1
      let w_copy : Γ.Walk (position start robber t) (robber t).arrival :=
        (robber t).walk.copy hrob_dep rfl
      have hx_copy : x ∈ w_copy.support := by
        simpa [w_copy, SimpleGraph.Walk.support_copy] using hx
      let w_to_x : Γ.Walk (position start robber t) x := w_copy.takeUntil x hx_copy
      let w_comb : Γ.Walk base (position start robber t) :=
        (treeGeo hΓ base x).append w_to_x.reverse
      have hsub := treeGeo_support_subset_walk hΓ w_comb _ hmem_arr
      rw [SimpleGraph.Walk.support_append] at hsub
      have hmem_x : (cops 0 t).arrival ∈ (treeGeo hΓ base x).support := by
        rcases List.mem_append.mp hsub with hleft | hright
        · exact hleft
        · exfalso
          have hmem_w : (cops 0 t).arrival ∈ w_to_x.support := by
            have := List.mem_of_mem_tail hright
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          have hmem_copy : (cops 0 t).arrival ∈ w_copy.support :=
            SimpleGraph.Walk.support_takeUntil_subset_support w_copy hx_copy hmem_w
          have hmem_rob : (cops 0 t).arrival ∈ (robber t).walk.support := by
            simpa [w_copy, SimpleGraph.Walk.support_copy] using hmem_copy
          exact hnot_in_rob t hmem_rob
      have hle := tree_dist_le_of_mem_geo hΓ hmem_x
      omega

private lemma strongWin_one_of_isTree {V : Type u} {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    StrongWin Γ 1 :=
  weakWin_imp_strongWin (weakWin_one_of_isTree hΓ)

/-! ### Part 4: Hypotheses `H1`, `H2`, Main Reduction, and Exact Equivalence -/

/-- Settled (F. Lehner, Discrete Math. 348, 2025, 114559): weak cop-number dichotomy for
infinite non-tree finitely generated `Type 0` groups, reduced to basepoint `1` and `2 ≤ k`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    ¬ (cayleyGraph S).IsTree →
    (∃ k : ℕ, 2 ≤ k ∧
      ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
        ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
          HasWinningStrategy (cayleyGraph S) k (1 : G) copSpeed robberSpeed reach R) →
    ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
      ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
        HasWinningStrategy (cayleyGraph S) 1 (1 : G) copSpeed robberSpeed reach R

/-- Open Question K core (Lee, Martínez-Pedroza, Rodríguez-Quinche; Appenzeller and Klinge,
arXiv:2502.04540v2): strong cop-number dichotomy for infinite finitely generated `Type 0` groups
with infinite weak cop number, reduced to basepoint `1` and `2 ≤ k`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    ¬ (∃ k : ℕ, WeakWin (cayleyGraph S) k) →
    (∃ k : ℕ, 2 ≤ k ∧
      ∃ copSpeed : ℕ, 0 < copSpeed ∧
        ∀ robberSpeed : ℕ, 0 < robberSpeed → ∃ reach : ℕ, 0 < reach ∧
          ∀ R : ℕ, 0 < R →
            HasWinningStrategy (cayleyGraph S) k (1 : G) copSpeed robberSpeed reach R) →
    ∃ copSpeed : ℕ, 0 < copSpeed ∧
      ∀ robberSpeed : ℕ, 0 < robberSpeed → ∃ reach : ℕ, 0 < reach ∧
        ∀ R : ℕ, 0 < R →
          HasWinningStrategy (cayleyGraph S) 1 (1 : G) copSpeed robberSpeed reach R

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_04540_c2.main := by
  intro h1 h2 G _ _ S hS
  by_cases hfin : Finite G
  · exact ⟨Or.inl (weakWin_one_of_finite S hS), Or.inl (strongWin_one_of_finite S hS)⟩
  · have hinfG : Infinite G := not_finite_iff_infinite.mp hfin
    obtain ⟨G₀, _, S₀, e, hS₀, ⟨hiso⟩⟩ := exists_type0_model S hS
    have hinf₀ : Infinite G₀ := Equiv.infinite_iff e.toEquiv |>.mpr hinfG
    have hweak₀ : WeakWin (cayleyGraph S₀) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S₀) k := by
      by_cases htree : (cayleyGraph S₀).IsTree
      · exact Or.inl (weakWin_one_of_isTree htree)
      · by_cases hex : ∃ k, WeakWin (cayleyGraph S₀) k
        · left
          rcases hex with ⟨k, hk⟩
          have hk_pos : 0 < k := hk.1
          by_cases hk1 : k = 1
          · simpa [hk1] using hk
          · have hk2 : 2 ≤ k := by omega
            have hbase := (weakWin_cayley_iff_base_one S₀ k).mp hk
            have hwin1 := h1 G₀ S₀ hS₀ htree ⟨k, hk2, hbase.2⟩
            exact (weakWin_cayley_iff_base_one S₀ 1).mpr ⟨Nat.zero_lt_one, hwin1⟩
        · exact Or.inr hex
    have hstrong₀ : StrongWin (cayleyGraph S₀) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S₀) k := by
      rcases hweak₀ with hw1 | hnoweak
      · exact Or.inl (weakWin_imp_strongWin hw1)
      · by_cases hex : ∃ k, StrongWin (cayleyGraph S₀) k
        · left
          rcases hex with ⟨k, hk⟩
          have hk_pos : 0 < k := hk.1
          by_cases hk1 : k = 1
          · simpa [hk1] using hk
          · have hk2 : 2 ≤ k := by omega
            have hbase := (strongWin_cayley_iff_base_one S₀ k).mp hk
            have hwin1 := h2 G₀ S₀ hS₀ hnoweak ⟨k, hk2, hbase.2⟩
            exact (strongWin_cayley_iff_base_one S₀ 1).mpr ⟨Nat.zero_lt_one, hwin1⟩
        · exact Or.inr hex
    constructor
    · rcases hweak₀ with hw1 | hnoweak
      · exact Or.inl ((weakWin_iso hiso).mp hw1)
      · exact Or.inr (fun ⟨k, hk⟩ => hnoweak ⟨k, (weakWin_iso hiso).mpr hk⟩)
    · rcases hstrong₀ with hs1 | hnostrong
      · exact Or.inl ((strongWin_iso hiso).mp hs1)
      · exact Or.inr (fun ⟨k, hk⟩ => hnostrong ⟨k, (strongWin_iso hiso).mpr hk⟩)

private theorem main_implies : type_of% @OMA.S_arxiv_2502_04540_c2.main.{0} → H1 ∧ H2 := by
  intro hm
  constructor
  · intro G _ _ S hS _ ⟨k, hk2, hbase⟩
    have : Group.FG G := ⟨S, hS⟩
    have hk : WeakWin (cayleyGraph S) k :=
      (weakWin_cayley_iff_base_one S k).mpr ⟨by omega, hbase⟩
    rcases (hm G S hS).1 with hw1 | hnoweak
    · exact ((weakWin_cayley_iff_base_one S 1).mp hw1).2
    · exact absurd ⟨k, hk⟩ hnoweak
  · intro G _ _ S hS _ ⟨k, hk2, hbase⟩
    have : Group.FG G := ⟨S, hS⟩
    have hk : StrongWin (cayleyGraph S) k :=
      (strongWin_cayley_iff_base_one S k).mpr ⟨by omega, hbase⟩
    rcases (hm G S hS).2 with hs1 | hnostrong
    · exact ((strongWin_cayley_iff_base_one S 1).mp hs1).2
    · exact absurd ⟨k, hk⟩ hnostrong

end OMA.R_arxiv_2502_04540_c2_R1
