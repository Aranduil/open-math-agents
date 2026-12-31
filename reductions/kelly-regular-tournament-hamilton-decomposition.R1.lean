import OMAStatements.S_kelly_regular_tournament_hamilton_decomposition

-- Reduction kelly-regular-tournament-hamilton-decomposition.R1 of Kelly's conjecture on Hamilton decompositions of regular tournaments
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Structural reduction of Kelly's conjecture for regular tournaments

This reduction normalizes Kelly's conjecture to canonical vertex sets `Fin (2 * k + 1)` and
establishes the following unconditional results directly:

1. **Degree and odd-order characterization**: every regular tournament on a finite vertex type `V`
   has either `card V = 0` or `card V = 2 * k + 1`, with every vertex having outdegree and indegree
   equal to `k`.
2. **Reversal duality**: a regular tournament has a Hamilton decomposition iff its arc-reversal
   does.
3. **Small orders (`n = 0, 1, 3, 5, 7`)**: proved structurally from first principles without brute
   force over all tournaments, via the exact 1-pattern classification at `n = 5` and the 4-pattern
   classification (3 up to reversal) at `n = 7`.
4. **Prime-order circulant regular tournaments**: an infinite family covering all odd prime orders
   `p = 2 * k + 1` (including all Paley tournaments `QR_p`), decomposed explicitly by additive
   shifts on `ZMod p`.
5. **Robust outexpansion**: every regular tournament on `n = 2 * k + 1 ≥ 15` vertices is an
   explicit `(1/64, 1/4)`-robust outexpander: for every `S` with `n ≤ 4 * |S| ≤ 3 * n`, the set of
   vertices with at least `n / 64` in-neighbors in `S` has size at least `|S| + n / 64`.

The remaining open core (`k ≥ 4`, excluding prime-order circulants) is split into three
independent, mathematically natural hypotheses:
- `H1`: small finite orders `n ∈ {9, 11, 13}` (`k ∈ {4, 5, 6}`, non-prime-circulant).
- `H2`: vertex-transitive regular tournaments of order `2 * k + 1 ≥ 15` (non-prime-circulant;
  Alspach-Bermond symmetric core).
- `H3`: non-vertex-transitive regular tournaments of order `2 * k + 1 ≥ 15` equipped with the
  proved `(1/64, 1/4)`-robust outexpander property (Kuhn-Osthus / general core).
-/

namespace OMA.R_kelly_regular_tournament_hamilton_decomposition_R1

open OMA.S_kelly_regular_tournament_hamilton_decomposition

open scoped Classical

/-- A digraph on a finite type has a Kelly Hamilton decomposition. -/
private def HasHamiltonDecomp {V : Type*} [Fintype V] (T : Digraph V) : Prop :=
  ∃ C : Fin ((Fintype.card V - 1) / 2) → Equiv.Perm V,
    (∀ i, IsHamiltonCycle T (C i)) ∧ ∀ u v, T.Adj u v → ∃! i, C i u = v

/-- The out-neighborhood of a vertex as a `Finset`. -/
private noncomputable def outNbr {V : Type*} [Fintype V] (T : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => T.Adj v w)

/-- The in-neighborhood of a vertex as a `Finset`. -/
private noncomputable def inNbr {V : Type*} [Fintype V] (T : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => T.Adj w v)

/-- A tournament on `Fin (2 * k + 1)` is a prime-order circulant if `2 * k + 1` is prime and
`T` is translation-invariant under some identification with `ZMod (2 * k + 1)`. -/
private def IsPrimeCirculant {k : ℕ} (T : Digraph (Fin (2 * k + 1))) : Prop :=
  (2 * k + 1).Prime ∧
    ∃ e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1),
      ∀ x y : Fin (2 * k + 1), ∀ c : ZMod (2 * k + 1),
        T.Adj x y → T.Adj (e.symm (e x + c)) (e.symm (e y + c))

/-- A digraph is vertex-transitive if its automorphism group acts transitively on vertices. -/
private def IsVertexTransitive {V : Type*} (T : Digraph V) : Prop :=
  ∀ u v : V, ∃ φ : Equiv.Perm V, φ u = v ∧ ∀ x y, T.Adj (φ x) (φ y) ↔ T.Adj x y

/-- Explicit integer `(1/64, 1/4)`-robust outexpander property on `n = 2 * k + 1` vertices:
for every `S` with `n ≤ 4 * |S| ≤ 3 * n`, the set of vertices receiving at least `n / 64` arcs
from `S` satisfies `64 * |RN⁺(S)| ≥ 64 * |S| + n`. -/
private def IsRobustOutexpander64 {k : ℕ} (T : Digraph (Fin (2 * k + 1))) : Prop :=
  let n := 2 * k + 1
  ∀ S : Finset (Fin n), n ≤ 4 * S.card → 4 * S.card ≤ 3 * n →
    64 * S.card + n ≤
      64 * (Finset.univ.filter (fun v : Fin n => n ≤ 64 * (S.filter (fun u => T.Adj u v)).card)).card

/-- `H1`: Small remaining finite orders `n ∈ {9, 11, 13}` (`k ∈ {4, 5, 6}`), non-prime-circulant. -/
def H1 : Prop :=
  ∀ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) →
    ∀ T : Digraph (Fin (2 * k + 1)),
      IsRegularTournament T →
      ¬ ((2 * k + 1).Prime ∧
        ∃ e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1),
          ∀ x y : Fin (2 * k + 1), ∀ c : ZMod (2 * k + 1),
            T.Adj x y → T.Adj (e.symm (e x + c)) (e.symm (e y + c))) →
      ∃ C : Fin ((Fintype.card (Fin (2 * k + 1)) - 1) / 2) → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i, IsHamiltonCycle T (C i)) ∧ ∀ u v, T.Adj u v → ∃! i, C i u = v

/-- `H2`: Vertex-transitive regular tournaments of order `2 * k + 1 ≥ 15` that are not
prime-order circulants (Alspach-Bermond symmetric core). -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    ∀ T : Digraph (Fin (2 * k + 1)),
      IsRegularTournament T →
      (∀ u v : Fin (2 * k + 1), ∃ φ : Equiv.Perm (Fin (2 * k + 1)),
        φ u = v ∧ ∀ x y, T.Adj (φ x) (φ y) ↔ T.Adj x y) →
      ¬ ((2 * k + 1).Prime ∧
        ∃ e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1),
          ∀ x y : Fin (2 * k + 1), ∀ c : ZMod (2 * k + 1),
            T.Adj x y → T.Adj (e.symm (e x + c)) (e.symm (e y + c))) →
      ∃ C : Fin ((Fintype.card (Fin (2 * k + 1)) - 1) / 2) → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i, IsHamiltonCycle T (C i)) ∧ ∀ u v, T.Adj u v → ∃! i, C i u = v

/-- `H3`: Non-vertex-transitive regular tournaments of order `2 * k + 1 ≥ 15` equipped with the
`(1/64, 1/4)`-robust outexpander property (Kuhn-Osthus / general core). -/
def H3 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    ∀ T : Digraph (Fin (2 * k + 1)),
      IsRegularTournament T →
      ¬ (∀ u v : Fin (2 * k + 1), ∃ φ : Equiv.Perm (Fin (2 * k + 1)),
        φ u = v ∧ ∀ x y, T.Adj (φ x) (φ y) ↔ T.Adj x y) →
      (∀ S : Finset (Fin (2 * k + 1)),
        2 * k + 1 ≤ 4 * S.card → 4 * S.card ≤ 3 * (2 * k + 1) →
        64 * S.card + (2 * k + 1) ≤
          64 * (Finset.univ.filter (fun v : Fin (2 * k + 1) =>
            2 * k + 1 ≤ 64 * (S.filter (fun u => T.Adj u v)).card)).card) →
      ∃ C : Fin ((Fintype.card (Fin (2 * k + 1)) - 1) / 2) → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i, IsHamiltonCycle T (C i)) ∧ ∀ u v, T.Adj u v → ∃! i, C i u = v

section Helpers

private lemma tournament_irrefl {V : Type*} {T : Digraph V} (hT : IsTournament T) (v : V) :
    ¬ T.Adj v v := fun h => hT.1 v v h h

private lemma adj_of_mem_outNbr {V : Type*} [Fintype V] {T : Digraph V} {u v : V}
    (h : v ∈ outNbr T u) : T.Adj u v := (Finset.mem_filter.mp h).2

private lemma adj_of_mem_inNbr {V : Type*} [Fintype V] {T : Digraph V} {u v : V}
    (h : u ∈ inNbr T v) : T.Adj u v := (Finset.mem_filter.mp h).2

private lemma outNbr_card_eq_ncard {V : Type*} [Fintype V] (T : Digraph V) (v : V) :
    (outNbr T v).card = {w | T.Adj v w}.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp [outNbr]

private lemma inNbr_card_eq_ncard {V : Type*} [Fintype V] (T : Digraph V) (v : V) :
    (inNbr T v).card = {w | T.Adj w v}.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp [inNbr]

private lemma outNbr_disjoint_inNbr {V : Type*} [Fintype V] {T : Digraph V} (hT : IsTournament T)
    (v : V) : Disjoint (outNbr T v) (inNbr T v) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [outNbr, inNbr, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  exact hT.1 v w hw1 hw2

private lemma outNbr_union_inNbr {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V}
    (hT : IsTournament T) (v : V) : outNbr T v ∪ inNbr T v = Finset.univ.erase v := by
  ext w
  simp only [Finset.mem_union, outNbr, inNbr, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · rintro (h | h)
    · rintro rfl; exact tournament_irrefl hT w h
    · rintro rfl; exact tournament_irrefl hT w h
  · intro hne
    exact hT.2 v w hne.symm

private lemma outdeg_add_indeg {V : Type*} [Fintype V] {T : Digraph V} (hT : IsTournament T) (v : V) :
    (outNbr T v).card + (inNbr T v).card + 1 = Fintype.card V := by
  classical
  have h1 : (outNbr T v).card + (inNbr T v).card = (outNbr T v ∪ inNbr T v).card :=
    (Finset.card_union_of_disjoint (outNbr_disjoint_inNbr hT v)).symm
  rw [h1, outNbr_union_inNbr hT v, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma regular_degrees {V : Type*} [Fintype V] {T : Digraph V} (hT : IsRegularTournament T)
    (v : V) :
    2 * (outNbr T v).card + 1 = Fintype.card V ∧ (outNbr T v).card = (inNbr T v).card := by
  have heq : (outNbr T v).card = (inNbr T v).card := by
    rw [outNbr_card_eq_ncard, inNbr_card_eq_ncard]
    exact hT.2 v
  have hsum := outdeg_add_indeg hT.1 v
  omega

private lemma regular_card_zero_or_odd {V : Type*} [Fintype V] {T : Digraph V}
    (hT : IsRegularTournament T) :
    Fintype.card V = 0 ∨ ∃ k : ℕ, Fintype.card V = 2 * k + 1 := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    right
    exact ⟨(outNbr T v).card, (regular_degrees hT v).1.symm⟩
  · left
    exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)

private lemma regular_outdeg_eq {k : ℕ} {T : Digraph (Fin (2 * k + 1))} (hT : IsRegularTournament T)
    (v : Fin (2 * k + 1)) : (outNbr T v).card = k ∧ (inNbr T v).card = k := by
  have h := regular_degrees hT v
  rw [Fintype.card_fin] at h
  omega

/-- Transport of digraph structure along an equivalence `e : V ≃ W`. -/
private def mapDigraph {V W : Type*} (T : Digraph V) (e : V ≃ W) : Digraph W where
  Adj u v := T.Adj (e.symm u) (e.symm v)

private lemma isTournament_mapDigraph {V W : Type*} {T : Digraph V} (hT : IsTournament T) (e : V ≃ W) :
    IsTournament (mapDigraph T e) := by
  refine ⟨fun u v h1 h2 => hT.1 _ _ h1 h2, fun u v hne => ?_⟩
  exact hT.2 (e.symm u) (e.symm v) (fun h => hne (e.symm.injective h))

private lemma isRegularTournament_mapDigraph {V W : Type*} [Fintype V] [Fintype W] {T : Digraph V}
    (hT : IsRegularTournament T) (e : V ≃ W) :
    IsRegularTournament (mapDigraph T e) := by
  refine ⟨isTournament_mapDigraph hT.1 e, fun v => ?_⟩
  have h1 : {w | (mapDigraph T e).Adj v w} = e '' {w | T.Adj (e.symm v) w} := by
    ext w
    simp only [Set.mem_ofPred_eq, mapDigraph, Set.mem_image]
    constructor
    · intro h; exact ⟨e.symm w, h, e.apply_symm_apply w⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have h2 : {w | (mapDigraph T e).Adj w v} = e '' {w | T.Adj w (e.symm v)} := by
    ext w
    simp only [Set.mem_ofPred_eq, mapDigraph, Set.mem_image]
    constructor
    · intro h; exact ⟨e.symm w, h, e.apply_symm_apply w⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [h1, h2, Set.ncard_image_of_injective _ e.injective,
    Set.ncard_image_of_injective _ e.injective]
  exact hT.2 (e.symm v)

private lemma isHamiltonCycle_conj {V W : Type*} {T : Digraph V} (e : V ≃ W) {σ : Equiv.Perm W}
    (hσ : IsHamiltonCycle (mapDigraph T e) σ) :
    IsHamiltonCycle T ((e.trans σ).trans e.symm) := by
  rcases hσ with ⟨hcyc, hnofix, hadj⟩
  let τ : Equiv.Perm V := (e.trans σ).trans e.symm
  have hτ_apply : ∀ x : V, τ x = e.symm (σ (e x)) := fun _ => rfl
  have hτ_inv : ∀ x : V, τ⁻¹ x = e.symm (σ⁻¹ (e x)) := by
    intro x
    apply Equiv.Perm.inv_eq_iff_eq.mpr
    simp [hτ_apply]
  have hτ_pow : ∀ (n : ℕ) (w : W), (τ ^ n) (e.symm w) = e.symm ((σ ^ n) w) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ_apply, Equiv.apply_symm_apply]
      simp [pow_succ', Equiv.Perm.mul_apply]
  have hτ_inv_pow : ∀ (n : ℕ) (w : W), ((τ⁻¹) ^ n) (e.symm w) = e.symm (((σ⁻¹) ^ n) w) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ_inv, Equiv.apply_symm_apply]
      simp [pow_succ', Equiv.Perm.mul_apply]
  have hτ_zpow : ∀ (m : ℤ) (w : W), (τ ^ m) (e.symm w) = e.symm ((σ ^ m) w) := by
    intro m w
    cases m with
    | ofNat n => simpa using hτ_pow n w
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hτ_inv_pow (n + 1) w
  refine ⟨?_, ?_, ?_⟩
  · rcases hcyc with ⟨w0, hw0, hsame⟩
    refine ⟨e.symm w0, ?_, ?_⟩
    · intro h
      apply hw0
      have := congrArg e h
      simpa [hτ_apply] using this
    · intro y hy
      have hey : σ (e y) ≠ e y := by
        intro h
        apply hy
        have : e (τ y) = e y := by simpa [hτ_apply] using h
        exact e.injective this
      obtain ⟨m, hm⟩ := hsame hey
      refine ⟨m, ?_⟩
      rw [hτ_zpow, hm, Equiv.symm_apply_apply]
  · intro x hx
    apply hnofix (e x)
    have hx' : e (τ x) = e x := congrArg e hx
    simpa [hτ_apply] using hx'
  · intro x
    have h := hadj (e x)
    simpa [mapDigraph, hτ_apply] using h

private lemma hasHamiltonDecomp_of_mapDigraph {V W : Type*} [Fintype V] [Fintype W] {T : Digraph V}
    (e : V ≃ W) (h : HasHamiltonDecomp (mapDigraph T e)) : HasHamiltonDecomp T := by
  rcases h with ⟨C, hC, hpart⟩
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  refine ⟨fun i => (e.trans (C (Fin.cast (by rw [hcard]) i))).trans e.symm, ?_, ?_⟩
  · intro i
    exact isHamiltonCycle_conj e (hC _)
  · intro u v huv
    have huv' : (mapDigraph T e).Adj (e u) (e v) := by simpa [mapDigraph] using huv
    obtain ⟨j, hj, hjuniq⟩ := hpart (e u) (e v) huv'
    refine ⟨Fin.cast (by rw [hcard]) j, ?_, ?_⟩
    · simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.trans_apply, hj, Equiv.symm_apply_apply]
    · intro i hi
      have hi' : C (Fin.cast (by rw [hcard]) i) (e u) = e v := by
        have := congrArg e hi
        simpa using this
      have := hjuniq _ hi'
      ext
      simpa using congrArg Fin.val this

/-- Arc reversal of a digraph. -/
private def revDigraph {V : Type*} (T : Digraph V) : Digraph V where
  Adj u v := T.Adj v u

private lemma isRegularTournament_rev {V : Type*} [Fintype V] {T : Digraph V}
    (hT : IsRegularTournament T) : IsRegularTournament (revDigraph T) := by
  refine ⟨⟨fun u v h1 h2 => hT.1.1 v u h1 h2, fun u v hne => (hT.1.2 u v hne).symm⟩, fun v => ?_⟩
  exact (hT.2 v).symm

private lemma hasHamiltonDecomp_of_rev {V : Type*} [Fintype V] {T : Digraph V}
    (h : HasHamiltonDecomp (revDigraph T)) : HasHamiltonDecomp T := by
  rcases h with ⟨C, hC, hpart⟩
  refine ⟨fun i => (C i)⁻¹, ?_, ?_⟩
  · intro i
    rcases hC i with ⟨hcyc, hnofix, hadj⟩
    refine ⟨hcyc.inv, ?_, ?_⟩
    · intro x hx
      apply hnofix x
      have := congrArg (C i) hx
      simpa using this.symm
    · intro x
      have h1 := hadj ((C i)⁻¹ x)
      simpa [revDigraph] using h1
  · intro u v huv
    obtain ⟨i, hi, huniq⟩ := hpart v u huv
    refine ⟨i, ?_, ?_⟩
    · exact Equiv.Perm.inv_eq_iff_eq.mpr hi.symm
    · intro j hj
      exact huniq j (Equiv.Perm.inv_eq_iff_eq.mp hj).symm

/-- Construct `IsCycle` on a finite type from a single transitive orbit of a derangement. -/
private lemma isCycle_of_transitive_orbit {V : Type*} [Fintype V] [Nonempty V] {σ : Equiv.Perm V}
    (hnofix : ∀ x, σ x ≠ x) (v0 : V) (horb : ∀ x : V, ∃ n : ℕ, (σ ^ n) v0 = x) :
    σ.IsCycle := by
  refine ⟨v0, hnofix v0, fun x _ => ?_⟩
  obtain ⟨n, rfl⟩ := horb x
  exact ⟨(n : ℤ), by simp⟩

/-- Trivial decomposition for `card V = 0`. -/
private lemma hasHamiltonDecomp_card_zero {V : Type*} [Fintype V] (T : Digraph V)
    (h0 : Fintype.card V = 0) : HasHamiltonDecomp T := by
  have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
  refine ⟨fun i => Equiv.refl V, fun i => ?_, fun u => IsEmpty.elim ‹IsEmpty V› u⟩
  exfalso
  have hi : i.val < (Fintype.card V - 1) / 2 := i.isLt
  omega

/-- Trivial decomposition for `Fin 1`. -/
private lemma hasHamiltonDecomp_fin1 (T : Digraph (Fin 1)) (hT : IsTournament T) :
    HasHamiltonDecomp T := by
  refine ⟨fun i => Equiv.refl (Fin 1), fun i => ?_, fun u v huv => ?_⟩
  · exfalso; have hi := i.isLt; simp at hi
  · exfalso
    have heq : u = v := Subsingleton.elim u v
    subst heq
    exact tournament_irrefl hT u huv

/-- Structural proof for `n = 3` (`k = 1`). -/
private lemma hasHamiltonDecomp_fin3 (T : Digraph (Fin 3)) (hT : IsRegularTournament T) :
    HasHamiltonDecomp T := by
  have hdeg : ∀ v : Fin 3, (outNbr T v).card = 1 ∧ (inNbr T v).card = 1 :=
    fun v => @regular_outdeg_eq 1 T hT v
  have huniq_out : ∀ v : Fin 3, ∃! w : Fin 3, T.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg v).1
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ outNbr T v := by rw [hw]; simp
      exact (Finset.mem_filter.mp this).2
    · intro u hu
      have : u ∈ outNbr T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [hw, Finset.mem_singleton] at this
      exact this
  have huniq_in : ∀ w : Fin 3, ∃! v : Fin 3, T.Adj v w := by
    intro w
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hdeg w).2
    refine ⟨v, ?_, ?_⟩
    · have : v ∈ inNbr T w := by rw [hv]; simp
      exact (Finset.mem_filter.mp this).2
    · intro u hu
      have : u ∈ inNbr T w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [hv, Finset.mem_singleton] at this
      exact this
  let f : Fin 3 → Fin 3 := fun v => (huniq_out v).choose
  have hf_adj : ∀ v, T.Adj v (f v) := fun v => (huniq_out v).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro u v huv
    have h1 : T.Adj u (f v) := huv ▸ hf_adj u
    have h2 : T.Adj v (f v) := hf_adj v
    exact ((huniq_in (f v)).unique h1 h2)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_adj : ∀ v, T.Adj v (σ v) := hf_adj
  have hσ_nofix : ∀ v, σ v ≠ v := fun v hv => tournament_irrefl hT.1 v (by simpa [hv] using hσ_adj v)
  have hσ_no2 : ∀ v, σ (σ v) ≠ v := fun v hv =>
    hT.1.1 v (σ v) (hσ_adj v) (by simpa [hv] using hσ_adj (σ v))
  have hσ_cyc : σ.IsCycle := by
    apply isCycle_of_transitive_orbit hσ_nofix 0
    intro x
    have h01 : (0 : Fin 3) ≠ σ 0 := (hσ_nofix 0).symm
    have h02 : (0 : Fin 3) ≠ σ (σ 0) := (hσ_no2 0).symm
    have h12 : σ 0 ≠ σ (σ 0) := (hσ_nofix (σ 0)).symm
    have hcard : ({(0 : Fin 3), σ 0, σ (σ 0)} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    have huniv : ({(0 : Fin 3), σ 0, σ (σ 0)} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hx : x ∈ ({(0 : Fin 3), σ 0, σ (σ 0)} : Finset (Fin 3)) := by
      rw [huniv]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, by simp [pow_two]⟩
  refine ⟨fun _ => σ, fun _ => ⟨hσ_cyc, hσ_nofix, hσ_adj⟩, fun u v huv => ?_⟩
  refine ⟨⟨0, by decide⟩, (huniq_out u).unique (hσ_adj u) huv, fun j _ => ?_⟩
  ext
  have hj := j.isLt
  simp at hj
  omega

/-- Helper: extract 2 distinct elements from a `Finset` of cardinality 2. -/
private lemma exists_pair_of_card_two {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2) :
    ∃ x y, x ≠ y ∧ s = {x, y} := by
  exact Finset.card_eq_two.mp hs

/-- Helper: extract 3 distinct elements from a `Finset` of cardinality 3. -/
private lemma exists_triple_of_card_three {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = {x, y, z} := by
  exact Finset.card_eq_three.mp hs

/-- Canonical regular tournament on `Fin 5`: vertices `0, a₁=1, a₂=2, b₁=3, b₂=4`. -/
private def T5 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 4 ∨ v = 0)) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1))

private def perm5_0 : Equiv.Perm (Fin 5) where
  toFun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  invFun | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def perm5_1 : Equiv.Perm (Fin 5) where
  toFun | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1
  invFun | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 1 | 4 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma isCycle_perm5_0 : perm5_0.IsCycle := by
  apply isCycle_of_transitive_orbit (by intro x; fin_cases x <;> decide) 0
  intro x; fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

private lemma isCycle_perm5_1 : perm5_1.IsCycle := by
  apply isCycle_of_transitive_orbit (by intro x; fin_cases x <;> decide) 0
  intro x; fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩

private lemma hasHamiltonDecomp_T5 : HasHamiltonDecomp T5 := by
  refine ⟨fun i => if i.val = 0 then perm5_0 else perm5_1, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨isCycle_perm5_0, fun x => by fin_cases x <;> decide,
        fun x => by fin_cases x <;> simp [T5, perm5_0]⟩
    · exact ⟨isCycle_perm5_1, fun x => by fin_cases x <;> decide,
        fun x => by fin_cases x <;> simp [T5, perm5_1]⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [T5] at huv
    all_goals first
      | exact ⟨⟨0, by decide⟩, rfl, fun j hj => by fin_cases j <;> simp [perm5_0, perm5_1] at hj ⊢⟩
      | exact ⟨⟨1, by decide⟩, rfl, fun j hj => by fin_cases j <;> simp [perm5_0, perm5_1] at hj ⊢⟩

/-- Every regular tournament on `Fin 5` is isomorphic to `T5`, hence has a Hamilton decomposition. -/
private lemma hasHamiltonDecomp_fin5 (T : Digraph (Fin 5)) (hT : IsRegularTournament T) :
    HasHamiltonDecomp T := by
  have hdeg : ∀ v : Fin 5, (outNbr T v).card = 2 ∧ (inNbr T v).card = 2 :=
    fun v => @regular_outdeg_eq 2 T hT v
  obtain ⟨x1, x2, hxne, hA0⟩ := exists_pair_of_card_two (hdeg 0).1
  obtain ⟨y1, y2, hyne, hB0⟩ := exists_pair_of_card_two (hdeg 0).2
  -- Orient the pairs inside `A` and `B`
  have ⟨a1, a2, hane, ha_adj, hA⟩ :
      ∃ a1 a2 : Fin 5, a1 ≠ a2 ∧ T.Adj a1 a2 ∧ outNbr T 0 = {a1, a2} := by
    rcases hT.1.2 x1 x2 hxne with h | h
    · exact ⟨x1, x2, hxne, h, hA0⟩
    · exact ⟨x2, x1, hxne.symm, h, by rw [hA0, Finset.pair_comm]⟩
  have ⟨b1, b2, hbne, hb_adj, hB⟩ :
      ∃ b1 b2 : Fin 5, b1 ≠ b2 ∧ T.Adj b1 b2 ∧ inNbr T 0 = {b1, b2} := by
    rcases hT.1.2 y1 y2 hyne with h | h
    · exact ⟨y1, y2, hyne, h, hB0⟩
    · exact ⟨y2, y1, hyne.symm, h, by rw [hB0, Finset.pair_comm]⟩
  have h0a1 : T.Adj 0 a1 := adj_of_mem_outNbr (by rw [hA]; simp)
  have h0a2 : T.Adj 0 a2 := adj_of_mem_outNbr (by rw [hA]; simp)
  have hb10 : T.Adj b1 0 := adj_of_mem_inNbr (by rw [hB]; simp)
  have hb20 : T.Adj b2 0 := adj_of_mem_inNbr (by rw [hB]; simp)
  have hdisj : Disjoint (outNbr T 0) (inNbr T 0) := outNbr_disjoint_inNbr hT.1 0
  have ha1_ne0 : a1 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ h0a1)
  have ha2_ne0 : a2 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ h0a2)
  have hb1_ne0 : b1 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hb10)
  have hb2_ne0 : b2 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hb20)
  have ha1_neb1 : a1 ≠ b1 := fun h =>
    Finset.disjoint_left.mp hdisj (show a1 ∈ outNbr T 0 by rw [hA]; simp)
      (show a1 ∈ inNbr T 0 by rw [hB, h]; simp)
  have ha1_neb2 : a1 ≠ b2 := fun h =>
    Finset.disjoint_left.mp hdisj (show a1 ∈ outNbr T 0 by rw [hA]; simp)
      (show a1 ∈ inNbr T 0 by rw [hB, h]; simp)
  have ha2_neb1 : a2 ≠ b1 := fun h =>
    Finset.disjoint_left.mp hdisj (show a2 ∈ outNbr T 0 by rw [hA]; simp)
      (show a2 ∈ inNbr T 0 by rw [hB, h]; simp)
  have ha2_neb2 : a2 ≠ b2 := fun h =>
    Finset.disjoint_left.mp hdisj (show a2 ∈ outNbr T 0 by rw [hA]; simp)
      (show a2 ∈ inNbr T 0 by rw [hB, h]; simp)
  -- `a2` loses to `0` and `a1`, so `outNbr T a2 ⊆ {b1, b2}` and card = 2 forces `a2 → b1, b2`
  have ha2_sub : outNbr T a2 ⊆ {b1, b2} := by
    intro w hw
    have hadj : T.Adj a2 w := (Finset.mem_filter.mp hw).2
    have hw_ne0 : w ≠ 0 := fun h => hT.1.1 0 a2 h0a2 (h ▸ hadj)
    have hw_nea1 : w ≠ a1 := fun h => hT.1.1 a1 a2 ha_adj (h ▸ hadj)
    have hw_nea2 : w ≠ a2 := fun h => tournament_irrefl hT.1 a2 (h ▸ hadj)
    have hw_mem : w ∈ outNbr T 0 ∪ inNbr T 0 := by
      rw [outNbr_union_inNbr hT.1 0, Finset.mem_erase]
      exact ⟨hw_ne0, Finset.mem_univ _⟩
    rw [hA, hB] at hw_mem
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with (rfl | rfl) | (rfl | rfl)
    · exact absurd rfl hw_nea1
    · exact absurd rfl hw_nea2
    · simp
    · simp
  have ha2_eq : outNbr T a2 = {b1, b2} :=
    Finset.eq_of_subset_of_card_le ha2_sub (by rw [(hdeg a2).1, Finset.card_pair hbne])
  have ha2b1 : T.Adj a2 b1 := adj_of_mem_outNbr (by rw [ha2_eq]; simp)
  have ha2b2 : T.Adj a2 b2 := adj_of_mem_outNbr (by rw [ha2_eq]; simp)
  -- `b1` beats `0` and `b2`, so `outNbr T b1 = {0, b2}`, hence `b1` cannot beat `a1`, so `a1 → b1`
  have hb1_sub : ({0, b2} : Finset (Fin 5)) ⊆ outNbr T b1 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb10⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_adj⟩
  have hb1_eq : outNbr T b1 = {0, b2} :=
    (Finset.eq_of_subset_of_card_le hb1_sub (by rw [(hdeg b1).1, Finset.card_pair hb2_ne0.symm])).symm
  have ha1b1 : T.Adj a1 b1 := by
    rcases hT.1.2 a1 b1 ha1_neb1 with h | h
    · exact h
    · exfalso
      have hmem : a1 ∈ outNbr T b1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hb1_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h2
      · exact ha1_ne0 h0
      · exact ha1_neb2 h2
  -- `a1` beats `a2` and `b1`, so `outNbr T a1 = {a2, b1}`, hence `b2 → a1`
  have ha1_sub : ({a2, b1} : Finset (Fin 5)) ⊆ outNbr T a1 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_adj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1b1⟩
  have ha1_eq : outNbr T a1 = {a2, b1} :=
    (Finset.eq_of_subset_of_card_le ha1_sub (by rw [(hdeg a1).1, Finset.card_pair ha2_neb1])).symm
  have hb2a1 : T.Adj b2 a1 := by
    rcases hT.1.2 b2 a1 ha1_neb2.symm with h | h
    · exact h
    · exfalso
      have hmem : b2 ∈ outNbr T a1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [ha1_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact ha2_neb2 h1.symm
      · exact hbne h2.symm
  -- Build the isomorphism `f : Fin 5 ≃ Fin 5` mapping `0,1,2,3,4` to `0,a1,a2,b1,b2`
  let g : Fin 5 → Fin 5
    | 0 => 0
    | 1 => a1
    | 2 => a2
    | 3 => b1
    | 4 => b2
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    all_goals first
      | exact absurd hij ha1_ne0.symm | exact absurd hij ha2_ne0.symm
      | exact absurd hij hb1_ne0.symm | exact absurd hij hb2_ne0.symm
      | exact absurd hij ha1_ne0 | exact absurd hij ha2_ne0
      | exact absurd hij hb1_ne0 | exact absurd hij hb2_ne0
      | exact absurd hij hane | exact absurd hij hane.symm
      | exact absurd hij hbne | exact absurd hij hbne.symm
      | exact absurd hij ha1_neb1 | exact absurd hij ha1_neb1.symm
      | exact absurd hij ha1_neb2 | exact absurd hij ha1_neb2.symm
      | exact absurd hij ha2_neb1 | exact absurd hij ha2_neb1.symm
      | exact absurd hij ha2_neb2 | exact absurd hij ha2_neb2.symm
  let e : Fin 5 ≃ Fin 5 := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm
  apply hasHamiltonDecomp_of_mapDigraph e
  have hmap : mapDigraph T e = T5 := by
    ext u v
    have hesymm : ∀ x, e.symm x = g x := fun _ => rfl
    simp only [mapDigraph, hesymm]
    fin_cases u <;> fin_cases v <;> simp [g, T5]
    all_goals first
      | exact tournament_irrefl hT.1 _
      | exact h0a1 | exact h0a2 | exact ha_adj | exact ha1b1
      | exact ha2b1 | exact ha2b2 | exact hb_adj | exact hb10 | exact hb20 | exact hb2a1
      | exact hT.1.1 _ _ h0a1 | exact hT.1.1 _ _ h0a2 | exact hT.1.1 _ _ ha_adj
      | exact hT.1.1 _ _ ha1b1 | exact hT.1.1 _ _ ha2b1 | exact hT.1.1 _ _ ha2b2
      | exact hT.1.1 _ _ hb_adj | exact hT.1.1 _ _ hb10 | exact hT.1.1 _ _ hb20
      | exact hT.1.1 _ _ hb2a1
  rw [hmap]
  exact hasHamiltonDecomp_T5

/-- Every tournament on 3 distinct vertices is either a directed 3-cycle or a transitive triple. -/
private lemma classify_triple {V : Type*} [DecidableEq V] {T : Digraph V} (hT : IsTournament T)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∃ u v w, ({u, v, w} : Finset V) = {x, y, z} ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      T.Adj u v ∧ T.Adj v w ∧ T.Adj w u) ∨
    (∃ u v w, ({u, v, w} : Finset V) = {x, y, z} ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      T.Adj u v ∧ T.Adj v w ∧ T.Adj u w) := by
  rcases hT.2 x y hxy with h1 | h1 <;>
  rcases hT.2 y z hyz with h2 | h2 <;>
  rcases hT.2 x z hxz with h3 | h3
  · exact Or.inr ⟨x, y, z, rfl, hxy, hxz, hyz, h1, h2, h3⟩
  · exact Or.inl ⟨x, y, z, rfl, hxy, hxz, hyz, h1, h2, h3⟩
  · exact Or.inr ⟨x, z, y, by ext a; simp; tauto, hxz, hxy, hyz.symm, h3, h2, h1⟩
  · exact Or.inr ⟨z, x, y, by ext a; simp; tauto, hxz.symm, hyz.symm, hxy, h3, h1, h2⟩
  · exact Or.inr ⟨y, x, z, by ext a; simp; tauto, hxy.symm, hyz, hxz, h1, h3, h2⟩
  · exact Or.inr ⟨y, z, x, by ext a; simp; tauto, hyz, hxy.symm, hxz.symm, h2, h3, h1⟩
  · exact Or.inl ⟨x, z, y, by ext a; simp; tauto, hxz, hxy, hyz.symm, h3, h2, h1⟩
  · exact Or.inr ⟨z, y, x, by ext a; simp; tauto, hyz.symm, hxz.symm, hxy.symm, h2, h1, h3⟩

/-- Helper to build a `Perm (Fin 7)` from an explicit table. -/
private def mkPerm7 (f g : Fin 7 → Fin 7) (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 7) where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr

/-- The four canonical regular tournaments on `Fin 7` (vertices `0`, `A={1,2,3}`, `B={4,5,6}`). -/
private def T7_cc_fwd : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 5 ∨ v = 6)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 5 ∨ v = 1)) ∨
    (u = 5 ∧ (v = 6 ∨ v = 2)) ∨
    (u = 6 ∧ (v = 4 ∨ v = 3))

private def T7_cc_rev : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 5 ∨ v = 6)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 6 ∨ v = 1)) ∨
    (u = 5 ∧ (v = 4 ∨ v = 2)) ∨
    (u = 6 ∧ (v = 5 ∨ v = 3))

private def T7_ct : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 4 ∨ v = 6)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 5 ∨ v = 6)) ∨
    (u = 5 ∧ (v = 6 ∨ v = 1)) ∨
    (u = 6 ∧ (v = 2 ∨ v = 3))

private def T7_tt : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨
    (u = 4 ∧ (v = 5 ∨ v = 6)) ∨
    (u = 5 ∧ (v = 6 ∨ v = 1)) ∨
    (u = 6 ∧ (v = 1 ∨ v = 2))

private lemma hasHamiltonDecomp_T7_aux (T : Digraph (Fin 7))
    (c0 c1 c2 : Equiv.Perm (Fin 7))
    (hc0 : IsHamiltonCycle T c0) (hc1 : IsHamiltonCycle T c1) (hc2 : IsHamiltonCycle T c2)
    (hpart : ∀ u v : Fin 7, T.Adj u v →
      (c0 u = v ∧ c1 u ≠ v ∧ c2 u ≠ v) ∨
      (c0 u ≠ v ∧ c1 u = v ∧ c2 u ≠ v) ∨
      (c0 u ≠ v ∧ c1 u ≠ v ∧ c2 u = v)) :
    HasHamiltonDecomp T := by
  let C : Fin 3 → Equiv.Perm (Fin 7)
    | ⟨0, _⟩ => c0
    | ⟨1, _⟩ => c1
    | ⟨2, _⟩ => c2
  refine ⟨C, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro u v huv
    rcases hpart u v huv with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨⟨0, by decide⟩, h0, fun j hj => by fin_cases j <;> simp [C] at hj ⊢ <;> contradiction⟩
    · exact ⟨⟨1, by decide⟩, h1, fun j hj => by fin_cases j <;> simp [C] at hj ⊢ <;> contradiction⟩
    · exact ⟨⟨2, by decide⟩, h2, fun j hj => by fin_cases j <;> simp [C] at hj ⊢ <;> contradiction⟩

private lemma hasHamiltonDecomp_T7_cc_fwd : HasHamiltonDecomp T7_cc_fwd := by
  let c0 := mkPerm7
    (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 0)
    (fun | 0 => 6 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c1 := mkPerm7
    (fun | 0 => 2 | 2 => 4 | 4 => 1 | 1 => 6 | 6 => 3 | 3 => 5 | 5 => 0)
    (fun | 0 => 5 | 2 => 0 | 4 => 2 | 1 => 4 | 6 => 1 | 3 => 6 | 5 => 3)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c2 := mkPerm7
    (fun | 0 => 3 | 3 => 1 | 1 => 5 | 5 => 2 | 2 => 6 | 6 => 4 | 4 => 0)
    (fun | 0 => 4 | 3 => 0 | 1 => 3 | 5 => 1 | 2 => 5 | 6 => 2 | 4 => 6)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  refine hasHamiltonDecomp_T7_aux T7_cc_fwd c0 c1 c2 ?_ ?_ ?_ ?_
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_cc_fwd, c0, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_cc_fwd, c1, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨4, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_cc_fwd, c2, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
  · intro u v huv
    rcases huv with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    all_goals simp only [c0, c1, c2, mkPerm7, Equiv.coe_fn_mk]
    all_goals decide

private lemma hasHamiltonDecomp_T7_cc_rev : HasHamiltonDecomp T7_cc_rev := by
  let c0 := mkPerm7
    (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 6 | 6 => 5 | 5 => 0)
    (fun | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 6 => 4 | 5 => 6)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c1 := mkPerm7
    (fun | 0 => 2 | 2 => 6 | 6 => 3 | 3 => 1 | 1 => 5 | 5 => 4 | 4 => 0)
    (fun | 0 => 4 | 2 => 0 | 6 => 2 | 3 => 6 | 1 => 3 | 5 => 1 | 4 => 5)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c2 := mkPerm7
    (fun | 0 => 3 | 3 => 5 | 5 => 2 | 2 => 4 | 4 => 1 | 1 => 6 | 6 => 0)
    (fun | 0 => 6 | 3 => 0 | 5 => 3 | 2 => 5 | 4 => 2 | 1 => 4 | 6 => 1)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  refine hasHamiltonDecomp_T7_aux T7_cc_rev c0 c1 c2 ?_ ?_ ?_ ?_
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_cc_rev, c0, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_cc_rev, c1, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨2, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_cc_rev, c2, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨6, rfl⟩
  · intro u v huv
    rcases huv with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    all_goals simp only [c0, c1, c2, mkPerm7, Equiv.coe_fn_mk]
    all_goals decide

private lemma hasHamiltonDecomp_T7_ct : HasHamiltonDecomp T7_ct := by
  let c0 := mkPerm7
    (fun | 0 => 1 | 1 => 2 | 2 => 5 | 5 => 6 | 6 => 3 | 3 => 4 | 4 => 0)
    (fun | 0 => 4 | 1 => 0 | 2 => 1 | 5 => 2 | 6 => 5 | 3 => 6 | 4 => 3)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c1 := mkPerm7
    (fun | 0 => 2 | 2 => 3 | 3 => 5 | 5 => 1 | 1 => 4 | 4 => 6 | 6 => 0)
    (fun | 0 => 6 | 2 => 0 | 3 => 2 | 5 => 3 | 1 => 5 | 4 => 1 | 6 => 4)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c2 := mkPerm7
    (fun | 0 => 3 | 3 => 1 | 1 => 6 | 6 => 2 | 2 => 4 | 4 => 5 | 5 => 0)
    (fun | 0 => 5 | 3 => 0 | 1 => 3 | 6 => 1 | 2 => 6 | 4 => 2 | 5 => 4)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  refine hasHamiltonDecomp_T7_aux T7_ct c0 c1 c2 ?_ ?_ ?_ ?_
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_ct, c0, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_ct, c1, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_ct, c2, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
  · intro u v huv
    rcases huv with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    all_goals simp only [c0, c1, c2, mkPerm7, Equiv.coe_fn_mk]
    all_goals decide

private lemma hasHamiltonDecomp_T7_tt : HasHamiltonDecomp T7_tt := by
  let c0 := mkPerm7
    (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 0)
    (fun | 0 => 6 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c1 := mkPerm7
    (fun | 0 => 2 | 2 => 4 | 4 => 6 | 6 => 1 | 1 => 3 | 3 => 5 | 5 => 0)
    (fun | 0 => 5 | 2 => 0 | 4 => 2 | 6 => 4 | 1 => 6 | 3 => 1 | 5 => 3)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  let c2 := mkPerm7
    (fun | 0 => 3 | 3 => 6 | 6 => 2 | 2 => 5 | 5 => 1 | 1 => 4 | 4 => 0)
    (fun | 0 => 4 | 3 => 0 | 6 => 3 | 2 => 6 | 5 => 2 | 1 => 5 | 4 => 1)
    (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
  refine hasHamiltonDecomp_T7_aux T7_tt c0 c1 c2 ?_ ?_ ?_ ?_
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_tt, c0, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_tt, c1, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
  · refine ⟨isCycle_of_transitive_orbit (fun x => by fin_cases x <;> decide) 0 (fun x => ?_),
      fun x => by fin_cases x <;> decide,
      fun x => by fin_cases x <;> simp [T7_tt, c2, mkPerm7]⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
  · intro u v huv
    rcases huv with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    all_goals simp only [c0, c1, c2, mkPerm7, Equiv.coe_fn_mk]
    all_goals decide

/-- Build an equivalence `Fin 7 ≃ Fin 7` from `0`, `A = {a1,a2,a3}`, `B = {b1,b2,b3}` partitioning
`Fin 7`. -/
private lemma equiv_of_partition7 {T : Digraph (Fin 7)} (hT : IsTournament T)
    {a1 a2 a3 b1 b2 b3 : Fin 7}
    (hA : outNbr T 0 = {a1, a2, a3}) (hB : inNbr T 0 = {b1, b2, b3})
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    ∃ e : Fin 7 ≃ Fin 7,
      e.symm 0 = 0 ∧ e.symm 1 = a1 ∧ e.symm 2 = a2 ∧ e.symm 3 = a3 ∧
      e.symm 4 = b1 ∧ e.symm 5 = b2 ∧ e.symm 6 = b3 := by
  have hdisj : Disjoint (outNbr T 0) (inNbr T 0) := outNbr_disjoint_inNbr hT 0
  have hmemA : ∀ x ∈ ({a1, a2, a3} : Finset (Fin 7)), x ≠ 0 := by
    intro x hx h0
    have hx' : x ∈ outNbr T 0 := by rw [hA]; exact hx
    exact tournament_irrefl hT 0 (h0 ▸ (Finset.mem_filter.mp hx').2)
  have hmemB : ∀ x ∈ ({b1, b2, b3} : Finset (Fin 7)), x ≠ 0 := by
    intro x hx h0
    have hx' : x ∈ inNbr T 0 := by rw [hB]; exact hx
    exact tournament_irrefl hT 0 (h0 ▸ (Finset.mem_filter.mp hx').2)
  have hAB : ∀ a ∈ ({a1, a2, a3} : Finset (Fin 7)), ∀ b ∈ ({b1, b2, b3} : Finset (Fin 7)), a ≠ b := by
    intro a ha b hb hab
    exact Finset.disjoint_left.mp hdisj (by rw [hA]; exact ha) (by rw [hB, hab]; exact hb)
  have ha10 : a1 ≠ 0 := hmemA a1 (by simp)
  have ha20 : a2 ≠ 0 := hmemA a2 (by simp)
  have ha30 : a3 ≠ 0 := hmemA a3 (by simp)
  have hb10 : b1 ≠ 0 := hmemB b1 (by simp)
  have hb20 : b2 ≠ 0 := hmemB b2 (by simp)
  have hb30 : b3 ≠ 0 := hmemB b3 (by simp)
  have ha1b1 : a1 ≠ b1 := hAB a1 (by simp) b1 (by simp)
  have ha1b2 : a1 ≠ b2 := hAB a1 (by simp) b2 (by simp)
  have ha1b3 : a1 ≠ b3 := hAB a1 (by simp) b3 (by simp)
  have ha2b1 : a2 ≠ b1 := hAB a2 (by simp) b1 (by simp)
  have ha2b2 : a2 ≠ b2 := hAB a2 (by simp) b2 (by simp)
  have ha2b3 : a2 ≠ b3 := hAB a2 (by simp) b3 (by simp)
  have ha3b1 : a3 ≠ b1 := hAB a3 (by simp) b1 (by simp)
  have ha3b2 : a3 ≠ b2 := hAB a3 (by simp) b2 (by simp)
  have ha3b3 : a3 ≠ b3 := hAB a3 (by simp) b3 (by simp)
  let g : Fin 7 → Fin 7
    | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => b1 | 5 => b2 | 6 => b3
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [g] at hij ⊢
    all_goals first
      | rfl
      | exact absurd hij ha10 | exact absurd hij ha10.symm
      | exact absurd hij ha20 | exact absurd hij ha20.symm
      | exact absurd hij ha30 | exact absurd hij ha30.symm
      | exact absurd hij hb10 | exact absurd hij hb10.symm
      | exact absurd hij hb20 | exact absurd hij hb20.symm
      | exact absurd hij hb30 | exact absurd hij hb30.symm
      | exact absurd hij ha12 | exact absurd hij ha12.symm
      | exact absurd hij ha13 | exact absurd hij ha13.symm
      | exact absurd hij ha23 | exact absurd hij ha23.symm
      | exact absurd hij hb12 | exact absurd hij hb12.symm
      | exact absurd hij hb13 | exact absurd hij hb13.symm
      | exact absurd hij hb23 | exact absurd hij hb23.symm
      | exact absurd hij ha1b1 | exact absurd hij ha1b1.symm
      | exact absurd hij ha1b2 | exact absurd hij ha1b2.symm
      | exact absurd hij ha1b3 | exact absurd hij ha1b3.symm
      | exact absurd hij ha2b1 | exact absurd hij ha2b1.symm
      | exact absurd hij ha2b2 | exact absurd hij ha2b2.symm
      | exact absurd hij ha2b3 | exact absurd hij ha2b3.symm
      | exact absurd hij ha3b1 | exact absurd hij ha3b1.symm
      | exact absurd hij ha3b2 | exact absurd hij ha3b2.symm
      | exact absurd hij ha3b3 | exact absurd hij ha3b3.symm
  exact ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When `T` and `T'` are both tournaments on `Fin 7` and every arc of `T'` is an arc of `T`,
they are equal. -/
private lemma eq_of_tournament_le {V : Type*} {T T' : Digraph V}
    (hT : IsTournament T) (hT' : IsTournament T') (hle : ∀ u v, T'.Adj u v → T.Adj u v) :
    T = T' := by
  ext u v
  constructor
  · intro huv
    have hne : u ≠ v := fun h => tournament_irrefl hT u (h ▸ huv)
    rcases hT'.2 u v hne with h | h
    · exact h
    · exact absurd (hle v u h) (hT.1 u v huv)
  · exact hle u v

private lemma isTournament_T7_cc_fwd : IsTournament T7_cc_fwd := by
  refine ⟨fun u v h1 h2 => ?_, fun u v hne => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [T7_cc_fwd] at h1 h2
  · fin_cases u <;> fin_cases v <;> simp [T7_cc_fwd] at hne ⊢

private lemma isTournament_T7_cc_rev : IsTournament T7_cc_rev := by
  refine ⟨fun u v h1 h2 => ?_, fun u v hne => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [T7_cc_rev] at h1 h2
  · fin_cases u <;> fin_cases v <;> simp [T7_cc_rev] at hne ⊢

private lemma isTournament_T7_ct : IsTournament T7_ct := by
  refine ⟨fun u v h1 h2 => ?_, fun u v hne => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [T7_ct] at h1 h2
  · fin_cases u <;> fin_cases v <;> simp [T7_ct] at hne ⊢

private lemma isTournament_T7_tt : IsTournament T7_tt := by
  refine ⟨fun u v h1 h2 => ?_, fun u v hne => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [T7_tt] at h1 h2
  · fin_cases u <;> fin_cases v <;> simp [T7_tt] at hne ⊢

/-- Helper: if `T` is a regular tournament on `Fin 7` with `A = outNbr T 0` a 3-cycle and
`B = inNbr T 0` a transitive triple, then `T` is isomorphic to `T7_ct`. -/
private lemma hasHamiltonDecomp_fin7_ct {T : Digraph (Fin 7)} (hT : IsRegularTournament T)
    {a1 a2 a3 b1 b2 b3 : Fin 7}
    (hA : outNbr T 0 = {a1, a2, a3}) (hB : inNbr T 0 = {b1, b2, b3})
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (hc1 : T.Adj a1 a2) (hc2 : T.Adj a2 a3) (hc3 : T.Adj a3 a1)
    (ht1 : T.Adj b1 b2) (ht2 : T.Adj b2 b3) (ht3 : T.Adj b1 b3) :
    HasHamiltonDecomp T := by
  have hdeg := fun v => @regular_outdeg_eq 3 T hT v
  have hdisj := outNbr_disjoint_inNbr hT.1 0
  have h0A : T.Adj 0 a1 ∧ T.Adj 0 a2 ∧ T.Adj 0 a3 :=
    ⟨adj_of_mem_outNbr (by rw [hA]; simp),
     adj_of_mem_outNbr (by rw [hA]; simp),
     adj_of_mem_outNbr (by rw [hA]; simp)⟩
  have hB0 : T.Adj b1 0 ∧ T.Adj b2 0 ∧ T.Adj b3 0 :=
    ⟨adj_of_mem_inNbr (by rw [hB]; simp),
     adj_of_mem_inNbr (by rw [hB]; simp),
     adj_of_mem_inNbr (by rw [hB]; simp)⟩
  have hb1_ne0 : b1 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hB0.1)
  have hb2_ne0 : b2 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hB0.2.1)
  have hb3_ne0 : b3 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hB0.2.2)
  -- `b1` beats `0, b2, b3`, so `outNbr T b1 = {0, b2, b3}`, hence every `a ∈ A` beats `b1`
  have hb1_eq : outNbr T b1 = {0, b2, b3} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht3⟩
    · rw [(hdeg b1).1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hb23]
      · simp [hb2_ne0.symm, hb3_ne0.symm]
  have hA_to_b1 : ∀ a ∈ ({a1, a2, a3} : Finset (Fin 7)), T.Adj a b1 := by
    intro a ha
    have hne : a ≠ b1 := fun h =>
      Finset.disjoint_left.mp hdisj (by rw [hA]; exact ha) (by rw [hB, h]; simp)
    rcases hT.1.2 a b1 hne with h | h
    · exact h
    · exfalso
      have hmem : a ∈ outNbr T b1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hb1_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact tournament_irrefl hT.1 0 (adj_of_mem_outNbr (by rw [hA]; exact ha))
      · exact Finset.disjoint_left.mp hdisj (by rw [hA]; exact ha) (by rw [hB]; simp)
      · exact Finset.disjoint_left.mp hdisj (by rw [hA]; exact ha) (by rw [hB]; simp)
  -- `b2` beats `0` and `b3`, and loses to `b1`, so `b2` beats a unique `a* ∈ A`
  have hb2_inA : (outNbr T b2 ∩ {a1, a2, a3}).card = 1 := by
    have hsub : outNbr T b2 ⊆ {0, b3} ∪ {a1, a2, a3} := by
      intro w hw
      have hadj : T.Adj b2 w := (Finset.mem_filter.mp hw).2
      have hne1 : w ≠ b1 := fun h => hT.1.1 b1 b2 ht1 (h ▸ hadj)
      have hne2 : w ≠ b2 := fun h => tournament_irrefl hT.1 b2 (h ▸ hadj)
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hmem : w ∈ outNbr T 0 ∪ inNbr T 0 := by
          rw [outNbr_union_inNbr hT.1 0, Finset.mem_erase]; exact ⟨hw0, Finset.mem_univ _⟩
        rw [hA, hB] at hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        tauto
    have h03 : ({0, b3} : Finset (Fin 7)) ⊆ outNbr T b2 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0.2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩
    have hdisj03 : Disjoint ({0, b3} : Finset (Fin 7)) {a1, a2, a3} := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl
      · exact tournament_irrefl hT.1 0 (adj_of_mem_outNbr (by rw [hA]; exact hw2))
      · exact Finset.disjoint_left.mp hdisj (by rw [hA]; exact hw2) (by rw [hB]; simp)
    have hunion : outNbr T b2 = {0, b3} ∪ (outNbr T b2 ∩ {a1, a2, a3}) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hsub hw) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hw, h⟩
      · rintro (h | ⟨h, _⟩)
        · exact h03 h
        · exact h
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (hdisj03.mono_right Finset.inter_subset_right),
      (hdeg b2).1, Finset.card_pair hb3_ne0.symm] at hcard
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hb2_inA
  have hu_mem : u ∈ outNbr T b2 ∩ {a1, a2, a3} := by rw [hu]; simp
  have huA : u ∈ ({a1, a2, a3} : Finset (Fin 7)) := (Finset.mem_inter.mp hu_mem).2
  -- Rotate `(a1, a2, a3)` cyclically so that `u` is first
  suffices hrot : ∀ (p1 p2 p3 : Fin 7),
      outNbr T 0 = {p1, p2, p3} → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      T.Adj p1 p2 → T.Adj p2 p3 → T.Adj p3 p1 →
      outNbr T b2 ∩ {p1, p2, p3} = {p1} → HasHamiltonDecomp T by
    simp only [Finset.mem_insert, Finset.mem_singleton] at huA
    rcases huA with hu1 | hu2 | hu3
    · exact hrot a1 a2 a3 hA ha12 ha13 ha23 hc1 hc2 hc3 (hu1 ▸ hu)
    · exact hrot a2 a3 a1 (by rw [hA]; ext x; simp; tauto) ha23 ha12.symm ha13.symm hc2 hc3 hc1
        (by rw [show ({a2, a3, a1} : Finset (Fin 7)) = {a1, a2, a3} by ext x; simp; tauto]; exact hu2 ▸ hu)
    · exact hrot a3 a1 a2 (by rw [hA]; ext x; simp; tauto) ha13.symm ha23.symm ha12 hc3 hc1 hc2
        (by rw [show ({a3, a1, a2} : Finset (Fin 7)) = {a1, a2, a3} by ext x; simp; tauto]; exact hu3 ▸ hu)
  intro p1 p2 p3 hAp hp12 hp13 hp23 hpc1 hpc2 hpc3 hb2p1
  have hpA : ∀ a ∈ ({p1, p2, p3} : Finset (Fin 7)), T.Adj 0 a ∧ T.Adj a b1 := by
    intro a ha
    have ha' : a ∈ ({a1, a2, a3} : Finset (Fin 7)) := by
      have : a ∈ outNbr T 0 := by rw [hAp]; exact ha
      rwa [hA] at this
    exact ⟨adj_of_mem_outNbr (by rw [hAp]; exact ha), hA_to_b1 a ha'⟩
  have hb2_to_p1 : T.Adj b2 p1 := by
    have hp1m : p1 ∈ outNbr T b2 ∩ {p1, p2, p3} := by rw [hb2p1]; simp
    exact adj_of_mem_outNbr (Finset.mem_inter.mp hp1m).1
  have hpAB : ∀ p ∈ ({p1, p2, p3} : Finset (Fin 7)), ∀ b ∈ ({b1, b2, b3} : Finset (Fin 7)), p ≠ b :=
    fun p hp b hb hpb => Finset.disjoint_left.mp hdisj (by rw [hAp]; exact hp) (by rw [hB, hpb]; exact hb)
  have hp2_to_b2 : T.Adj p2 b2 := by
    have hne : p2 ≠ b2 := hpAB p2 (by simp) b2 (by simp)
    rcases hT.1.2 p2 b2 hne with h | h
    · exact h
    · exfalso
      have : p2 ∈ outNbr T b2 ∩ {p1, p2, p3} :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩
      rw [hb2p1, Finset.mem_singleton] at this
      exact hp12.symm this
  have hp3_to_b2 : T.Adj p3 b2 := by
    have hne : p3 ≠ b2 := hpAB p3 (by simp) b2 (by simp)
    rcases hT.1.2 p3 b2 hne with h | h
    · exact h
    · exfalso
      have : p3 ∈ outNbr T b2 ∩ {p1, p2, p3} :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩
      rw [hb2p1, Finset.mem_singleton] at this
      exact hp13.symm this
  -- `p1` already loses to `0, p3, b2` (`indeg = 3`), so `p1 → b3`!
  have hp1_in : inNbr T p1 = {0, p3, b2} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpA p1 (by simp)).1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2_to_p1⟩
    · have hp3_ne0 : p3 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ (hpA p3 (by simp)).1)
      have hp3_neb2 : p3 ≠ b2 := hpAB p3 (by simp) b2 (by simp)
      rw [(hdeg p1).2, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hp3_neb2]
      · simp [hp3_ne0.symm, hb2_ne0.symm]
  have hp1_to_b3 : T.Adj p1 b3 := by
    have hne : p1 ≠ b3 := hpAB p1 (by simp) b3 (by simp)
    rcases hT.1.2 p1 b3 hne with h | h
    · exact h
    · exfalso
      have hmem : b3 ∈ inNbr T p1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hp1_in] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | hp | hb
      · exact hb3_ne0 h0
      · exact hpAB p3 (by simp) b3 (by simp) hp.symm
      · exact hb23.symm hb
  -- `p2` beats `p3, b1, b2` (`outdeg = 3`), so `b3 → p2`; `p3` beats `p1, b1, b2`, so `b3 → p3`!
  have hp2_out : outNbr T p2 = {p3, b1, b2} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpA p2 (by simp)).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_to_b2⟩
    · have hp3_neb1 : p3 ≠ b1 := hpAB p3 (by simp) b1 (by simp)
      have hp3_neb2 : p3 ≠ b2 := hpAB p3 (by simp) b2 (by simp)
      rw [(hdeg p2).1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hb12]
      · simp [hp3_neb1, hp3_neb2]
  have hb3_to_p2 : T.Adj b3 p2 := by
    have hne : b3 ≠ p2 := (hpAB p2 (by simp) b3 (by simp)).symm
    rcases hT.1.2 b3 p2 hne with h | h
    · exact h
    · exfalso
      have hmem : b3 ∈ outNbr T p2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hp2_out] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hp | h1 | h2
      · exact hpAB p3 (by simp) b3 (by simp) hp.symm
      · exact hb13.symm h1
      · exact hb23.symm h2
  have hp3_out : outNbr T p3 = {p1, b1, b2} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpA p3 (by simp)).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3_to_b2⟩
    · have hp1_neb1 : p1 ≠ b1 := hpAB p1 (by simp) b1 (by simp)
      have hp1_neb2 : p1 ≠ b2 := hpAB p1 (by simp) b2 (by simp)
      rw [(hdeg p3).1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hb12]
      · simp [hp1_neb1, hp1_neb2]
  have hb3_to_p3 : T.Adj b3 p3 := by
    have hne : b3 ≠ p3 := (hpAB p3 (by simp) b3 (by simp)).symm
    rcases hT.1.2 b3 p3 hne with h | h
    · exact h
    · exfalso
      have hmem : b3 ∈ outNbr T p3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hp3_out] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hp | h1 | h2
      · exact hpAB p1 (by simp) b3 (by simp) hp.symm
      · exact hb13.symm h1
      · exact hb23.symm h2
  obtain ⟨e, he0, he1, he2, he3, he4, he5, he6⟩ :=
    equiv_of_partition7 hT.1 hAp hB hp12 hp13 hp23 hb12 hb13 hb23
  apply hasHamiltonDecomp_of_mapDigraph e
  have hmap : mapDigraph T e = T7_ct := by
    apply eq_of_tournament_le (isTournament_mapDigraph hT.1 e) isTournament_T7_ct
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [T7_ct] at huv
    all_goals simp [mapDigraph, he0, he1, he2, he3, he4, he5, he6]
    all_goals first
      | exact (hpA p1 (by simp)).1 | exact (hpA p2 (by simp)).1 | exact (hpA p3 (by simp)).1
      | exact (hpA p1 (by simp)).2 | exact (hpA p2 (by simp)).2 | exact (hpA p3 (by simp)).2
      | exact hB0.1 | exact hB0.2.1 | exact hB0.2.2
      | exact hpc1 | exact hpc2 | exact hpc3 | exact ht1 | exact ht2 | exact ht3
      | exact hb2_to_p1 | exact hp2_to_b2 | exact hp3_to_b2
      | exact hp1_to_b3 | exact hb3_to_p2 | exact hb3_to_p3
  rw [hmap]
  exact hasHamiltonDecomp_T7_ct

/-- Structural proof for `n = 7` (`k = 3`): every regular tournament on `Fin 7` is isomorphic
(up to reversal) to one of the four canonical patterns `T7_cc_fwd`, `T7_cc_rev`, `T7_ct`, `T7_tt`. -/
private lemma hasHamiltonDecomp_fin7 (T : Digraph (Fin 7)) (hT : IsRegularTournament T) :
    HasHamiltonDecomp T := by
  have hdeg := fun v => @regular_outdeg_eq 3 T hT v
  obtain ⟨x1, x2, x3, hx12, hx13, hx23, hA0⟩ := exists_triple_of_card_three (hdeg 0).1
  obtain ⟨y1, y2, y3, hy12, hy13, hy23, hB0⟩ := exists_triple_of_card_three (hdeg 0).2
  rcases classify_triple hT.1 hx12 hx13 hx23 with
    ⟨a1, a2, a3, hAeq, ha12, ha13, ha23, hac1, hac2, hac3⟩ |
    ⟨a1, a2, a3, hAeq, ha12, ha13, ha23, hat1, hat2, hat3⟩ <;>
  rcases classify_triple hT.1 hy12 hy13 hy23 with
    ⟨b1, b2, b3, hBeq, hb12, hb13, hb23, hbc1, hbc2, hbc3⟩ |
    ⟨b1, b2, b3, hBeq, hb12, hb13, hb23, hbt1, hbt2, hbt3⟩
  · -- Case 1: Both `A` and `B` are 3-cycles (`T7_cc_fwd` or `T7_cc_rev`)
    have hA : outNbr T 0 = {a1, a2, a3} := hA0.trans hAeq.symm
    have hB : inNbr T 0 = {b1, b2, b3} := hB0.trans hBeq.symm
    have hdisj := outNbr_disjoint_inNbr hT.1 0
    -- Every `b ∈ B` has outdegree 1 into `A` (since `b → 0` and 1 arc in `B`)
    have hb_outA : ∀ b ∈ ({b1, b2, b3} : Finset (Fin 7)),
        (outNbr T b ∩ {a1, a2, a3}).card = 1 := by
      intro b hb
      have hb0 : T.Adj b 0 := adj_of_mem_inNbr (by rw [hB]; exact hb)
      have hnb : (outNbr T b ∩ {b1, b2, b3}).card = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with hb | hb | hb
        · rw [hb]
          have heq : outNbr T b1 ∩ {b1, b2, b3} = {b2} := by
            ext w; simp only [Finset.mem_inter, outNbr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw1 | hw2 | hw3⟩
              · exact absurd (hw1 ▸ hw) (tournament_irrefl hT.1 b1)
              · exact hw2
              · exact absurd (hw3 ▸ hw) (hT.1.1 b3 b1 hbc3)
            · rintro rfl; exact ⟨hbc1, Or.inr (Or.inl rfl)⟩
          rw [heq, Finset.card_singleton]
        · rw [hb]
          have heq : outNbr T b2 ∩ {b1, b2, b3} = {b3} := by
            ext w; simp only [Finset.mem_inter, outNbr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw1 | hw2 | hw3⟩
              · exact absurd (hw1 ▸ hw) (hT.1.1 b1 b2 hbc1)
              · exact absurd (hw2 ▸ hw) (tournament_irrefl hT.1 b2)
              · exact hw3
            · rintro rfl; exact ⟨hbc2, Or.inr (Or.inr rfl)⟩
          rw [heq, Finset.card_singleton]
        · rw [hb]
          have heq : outNbr T b3 ∩ {b1, b2, b3} = {b1} := by
            ext w; simp only [Finset.mem_inter, outNbr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw1 | hw2 | hw3⟩
              · exact hw1
              · exact absurd (hw2 ▸ hw) (hT.1.1 b2 b3 hbc2)
              · exact absurd (hw3 ▸ hw) (tournament_irrefl hT.1 b3)
            · rintro rfl; exact ⟨hbc3, Or.inl rfl⟩
          rw [heq, Finset.card_singleton]
      have hpart : outNbr T b = {0} ∪ (outNbr T b ∩ {a1, a2, a3}) ∪ (outNbr T b ∩ {b1, b2, b3}) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter]
        constructor
        · intro hw
          by_cases hw0 : w = 0
          · exact Or.inl (Or.inl hw0)
          · have hmem : w ∈ outNbr T 0 ∪ inNbr T 0 := by
              rw [outNbr_union_inNbr hT.1 0, Finset.mem_erase]; exact ⟨hw0, Finset.mem_univ _⟩
            rw [hA, hB] at hmem
            rcases Finset.mem_union.mp hmem with h | h
            · exact Or.inl (Or.inr ⟨hw, h⟩)
            · exact Or.inr ⟨hw, h⟩
        · rintro ((rfl | ⟨h, _⟩) | ⟨h, _⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩
          · exact h
          · exact h
      have h0notA : (0 : Fin 7) ∉ ({a1, a2, a3} : Finset (Fin 7)) := fun h =>
        tournament_irrefl hT.1 0 (adj_of_mem_outNbr (by rw [hA]; exact h))
      have h0notB : (0 : Fin 7) ∉ ({b1, b2, b3} : Finset (Fin 7)) := fun h =>
        tournament_irrefl hT.1 0 (adj_of_mem_inNbr (by rw [hB]; exact h))
      have hd1 : Disjoint ({0} : Finset (Fin 7)) (outNbr T b ∩ {a1, a2, a3}) := by
        rw [Finset.disjoint_singleton_left]; intro h; exact h0notA (Finset.mem_inter.mp h).2
      have hd2 : Disjoint ({0} ∪ (outNbr T b ∩ {a1, a2, a3})) (outNbr T b ∩ {b1, b2, b3}) := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_singleton_left]; intro h; exact h0notB (Finset.mem_inter.mp h).2
        · exact (hA ▸ hB ▸ hdisj).mono Finset.inter_subset_right Finset.inter_subset_right
      have hc := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, hnb, (hdeg b).1] at hc
      omega
    -- Every `a ∈ A` has indegree 1 from `B` (since `0 → a` and 1 arc in `A`)
    have ha_inB : ∀ a ∈ ({a1, a2, a3} : Finset (Fin 7)),
        (inNbr T a ∩ {b1, b2, b3}).card = 1 := by
      intro a ha
      have h0a : T.Adj 0 a := adj_of_mem_outNbr (by rw [hA]; exact ha)
      have hna : (inNbr T a ∩ {a1, a2, a3}).card = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha
        · rw [ha]
          have heq : inNbr T a1 ∩ {a1, a2, a3} = {a3} := by
            ext w; simp only [Finset.mem_inter, inNbr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw1 | hw2 | hw3⟩
              · exact absurd (hw1 ▸ hw) (tournament_irrefl hT.1 a1)
              · exact absurd (hw2 ▸ hw) (hT.1.1 a1 a2 hac1)
              · exact hw3
            · rintro rfl; exact ⟨hac3, Or.inr (Or.inr rfl)⟩
          rw [heq, Finset.card_singleton]
        · rw [ha]
          have heq : inNbr T a2 ∩ {a1, a2, a3} = {a1} := by
            ext w; simp only [Finset.mem_inter, inNbr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw1 | hw2 | hw3⟩
              · exact hw1
              · exact absurd (hw2 ▸ hw) (tournament_irrefl hT.1 a2)
              · exact absurd (hw3 ▸ hw) (hT.1.1 a2 a3 hac2)
            · rintro rfl; exact ⟨hac1, Or.inl rfl⟩
          rw [heq, Finset.card_singleton]
        · rw [ha]
          have heq : inNbr T a3 ∩ {a1, a2, a3} = {a2} := by
            ext w; simp only [Finset.mem_inter, inNbr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw1 | hw2 | hw3⟩
              · exact absurd (hw1 ▸ hw) (hT.1.1 a3 a1 hac3)
              · exact hw2
              · exact absurd (hw3 ▸ hw) (tournament_irrefl hT.1 a3)
            · rintro rfl; exact ⟨hac2, Or.inr (Or.inl rfl)⟩
          rw [heq, Finset.card_singleton]
      have hpart : inNbr T a = {0} ∪ (inNbr T a ∩ {a1, a2, a3}) ∪ (inNbr T a ∩ {b1, b2, b3}) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter]
        constructor
        · intro hw
          by_cases hw0 : w = 0
          · exact Or.inl (Or.inl hw0)
          · have hmem : w ∈ outNbr T 0 ∪ inNbr T 0 := by
              rw [outNbr_union_inNbr hT.1 0, Finset.mem_erase]; exact ⟨hw0, Finset.mem_univ _⟩
            rw [hA, hB] at hmem
            rcases Finset.mem_union.mp hmem with h | h
            · exact Or.inl (Or.inr ⟨hw, h⟩)
            · exact Or.inr ⟨hw, h⟩
        · rintro ((rfl | ⟨h, _⟩) | ⟨h, _⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0a⟩
          · exact h
          · exact h
      have h0notA : (0 : Fin 7) ∉ ({a1, a2, a3} : Finset (Fin 7)) := fun h =>
        tournament_irrefl hT.1 0 (adj_of_mem_outNbr (by rw [hA]; exact h))
      have h0notB : (0 : Fin 7) ∉ ({b1, b2, b3} : Finset (Fin 7)) := fun h =>
        tournament_irrefl hT.1 0 (adj_of_mem_inNbr (by rw [hB]; exact h))
      have hd1 : Disjoint ({0} : Finset (Fin 7)) (inNbr T a ∩ {a1, a2, a3}) := by
        rw [Finset.disjoint_singleton_left]; intro h; exact h0notA (Finset.mem_inter.mp h).2
      have hd2 : Disjoint ({0} ∪ (inNbr T a ∩ {a1, a2, a3})) (inNbr T a ∩ {b1, b2, b3}) := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_singleton_left]; intro h; exact h0notB (Finset.mem_inter.mp h).2
        · exact (hA ▸ hB ▸ hdisj).mono Finset.inter_subset_right Finset.inter_subset_right
      have hc := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, hna, (hdeg a).2] at hc
      omega
    -- Pick the unique `q_i ∈ B` beating `a_i` for `i = 1, 2, 3`
    obtain ⟨q1, hq1⟩ := Finset.card_eq_one.mp (ha_inB a1 (by simp))
    obtain ⟨q2, hq2⟩ := Finset.card_eq_one.mp (ha_inB a2 (by simp))
    obtain ⟨q3, hq3⟩ := Finset.card_eq_one.mp (ha_inB a3 (by simp))
    have hq1m : T.Adj q1 a1 ∧ q1 ∈ ({b1, b2, b3} : Finset (Fin 7)) := by
      have h := Finset.mem_inter.mp (by rw [hq1]; simp : q1 ∈ inNbr T a1 ∩ {b1, b2, b3})
      exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩
    have hq2m : T.Adj q2 a2 ∧ q2 ∈ ({b1, b2, b3} : Finset (Fin 7)) := by
      have h := Finset.mem_inter.mp (by rw [hq2]; simp : q2 ∈ inNbr T a2 ∩ {b1, b2, b3})
      exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩
    have hq3m : T.Adj q3 a3 ∧ q3 ∈ ({b1, b2, b3} : Finset (Fin 7)) := by
      have h := Finset.mem_inter.mp (by rw [hq3]; simp : q3 ∈ inNbr T a3 ∩ {b1, b2, b3})
      exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩
    have hq12 : q1 ≠ q2 := by
      rintro rfl
      have hs : ({a1, a2} : Finset (Fin 7)) ⊆ outNbr T q1 ∩ {a1, a2, a3} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1m.1⟩, by simp⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2m.1⟩, by simp⟩
      have hle := Finset.card_le_card hs
      rw [Finset.card_pair ha12, hb_outA q1 hq1m.2] at hle; omega
    have hq13 : q1 ≠ q3 := by
      rintro rfl
      have hs : ({a1, a3} : Finset (Fin 7)) ⊆ outNbr T q1 ∩ {a1, a2, a3} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1m.1⟩, by simp⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq3m.1⟩, by simp⟩
      have hle := Finset.card_le_card hs
      rw [Finset.card_pair ha13, hb_outA q1 hq1m.2] at hle; omega
    have hq23 : q2 ≠ q3 := by
      rintro rfl
      have hs : ({a2, a3} : Finset (Fin 7)) ⊆ outNbr T q2 ∩ {a1, a2, a3} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2m.1⟩, by simp⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq3m.1⟩, by simp⟩
      have hle := Finset.card_le_card hs
      rw [Finset.card_pair ha23, hb_outA q2 hq2m.2] at hle; omega
    have hBq : ({q1, q2, q3} : Finset (Fin 7)) = {b1, b2, b3} := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hq1m.2
        · exact hq2m.2
        · exact hq3m.2
      · have h1 : ({q1, q2, q3} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hq12, hq13]),
            Finset.card_insert_of_notMem (by simp [hq23]), Finset.card_singleton]
        have h2 : ({b1, b2, b3} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hb12, hb13]),
            Finset.card_insert_of_notMem (by simp [hb23]), Finset.card_singleton]
        omega
    have hBq' : inNbr T 0 = {q1, q2, q3} := by rw [hB, hBq]
    -- All non-matching arcs between `A` and `B` go from `A` to `B`
    have hab_cross : ∀ (a q : Fin 7), a ∈ ({a1, a2, a3} : Finset (Fin 7)) →
        q ∈ ({q1, q2, q3} : Finset (Fin 7)) →
        ((a = a1 ∧ q ≠ q1) ∨ (a = a2 ∧ q ≠ q2) ∨ (a = a3 ∧ q ≠ q3)) → T.Adj a q := by
      intro a q ha hq hne_pair
      have hne : a ≠ q := fun h =>
        Finset.disjoint_left.mp hdisj (by rw [hA]; exact ha) (by rw [hBq', h]; exact hq)
      rcases hT.1.2 a q hne with h | h
      · exact h
      · exfalso
        have hqb : q ∈ ({b1, b2, b3} : Finset (Fin 7)) := by rwa [← hBq]
        rcases hne_pair with ⟨ha1, hne1⟩ | ⟨ha2, hne2⟩ | ⟨ha3, hne3⟩
        · have : q ∈ inNbr T a1 ∩ {b1, b2, b3} :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1 ▸ h⟩, hqb⟩
          rw [hq1, Finset.mem_singleton] at this; exact hne1 this
        · have : q ∈ inNbr T a2 ∩ {b1, b2, b3} :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2 ▸ h⟩, hqb⟩
          rw [hq2, Finset.mem_singleton] at this; exact hne2 this
        · have : q ∈ inNbr T a3 ∩ {b1, b2, b3} :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3 ▸ h⟩, hqb⟩
          rw [hq3, Finset.mem_singleton] at this; exact hne3 this
    -- Since `{q1, q2, q3} = {b1, b2, b3}` is a 3-cycle, every vertex has outdegree 1 inside it,
    -- so either `q1 → q2 → q3 → q1` or `q1 → q3 → q2 → q1`!
    have hq_cyc : (T.Adj q1 q2 ∧ T.Adj q2 q3 ∧ T.Adj q3 q1) ∨
        (T.Adj q1 q3 ∧ T.Adj q3 q2 ∧ T.Adj q2 q1) := by
      have hno_sink : ∀ x ∈ ({b1, b2, b3} : Finset (Fin 7)),
          ∃ y ∈ ({b1, b2, b3} : Finset (Fin 7)), T.Adj x y := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨b2, by simp, hbc1⟩
        · exact ⟨b3, by simp, hbc2⟩
        · exact ⟨b1, by simp, hbc3⟩
      have hno_src : ∀ x ∈ ({b1, b2, b3} : Finset (Fin 7)),
          ∃ y ∈ ({b1, b2, b3} : Finset (Fin 7)), T.Adj y x := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨b3, by simp, hbc3⟩
        · exact ⟨b1, by simp, hbc1⟩
        · exact ⟨b2, by simp, hbc2⟩
      rcases hT.1.2 q1 q2 hq12 with h12 | h21
      · rcases hT.1.2 q2 q3 hq23 with h23 | h32
        · rcases hT.1.2 q3 q1 hq13.symm with h31 | h13
          · exact Or.inl ⟨h12, h23, h31⟩
          · exfalso
            obtain ⟨y, hy, hy3⟩ := hno_sink q3 hq3m.2
            rw [← hBq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with hy1 | hy2 | hy3'
            · exact hT.1.1 q1 q3 h13 (hy1 ▸ hy3)
            · exact hT.1.1 q2 q3 h23 (hy2 ▸ hy3)
            · exact tournament_irrefl hT.1 q3 (hy3' ▸ hy3)
        · exfalso
          obtain ⟨y, hy, hy2⟩ := hno_sink q2 hq2m.2
          rw [← hBq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy1 | hy2' | hy3
          · exact hT.1.1 q1 q2 h12 (hy1 ▸ hy2)
          · exact tournament_irrefl hT.1 q2 (hy2' ▸ hy2)
          · exact hT.1.1 q3 q2 h32 (hy3 ▸ hy2)
      · rcases hT.1.2 q1 q3 hq13 with h13 | h31
        · rcases hT.1.2 q3 q2 hq23.symm with h32 | h23
          · exact Or.inr ⟨h13, h32, h21⟩
          · exfalso
            obtain ⟨y, hy, hy2⟩ := hno_src q2 hq2m.2
            rw [← hBq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with hy1 | hy2' | hy3
            · exact hT.1.1 q2 q1 h21 (hy1 ▸ hy2)
            · exact tournament_irrefl hT.1 q2 (hy2' ▸ hy2)
            · exact hT.1.1 q2 q3 h23 (hy3 ▸ hy2)
        · exfalso
          obtain ⟨y, hy, hy1⟩ := hno_sink q1 hq1m.2
          rw [← hBq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy1' | hy2 | hy3
          · exact tournament_irrefl hT.1 q1 (hy1' ▸ hy1)
          · exact hT.1.1 q2 q1 h21 (hy2 ▸ hy1)
          · exact hT.1.1 q3 q1 h31 (hy3 ▸ hy1)
    obtain ⟨e, he0, he1, he2, he3, he4, he5, he6⟩ :=
      equiv_of_partition7 hT.1 hA hBq' ha12 ha13 ha23 hq12 hq13 hq23
    apply hasHamiltonDecomp_of_mapDigraph e
    have h0A : T.Adj 0 a1 ∧ T.Adj 0 a2 ∧ T.Adj 0 a3 :=
      ⟨adj_of_mem_outNbr (by rw [hA]; simp),
       adj_of_mem_outNbr (by rw [hA]; simp),
       adj_of_mem_outNbr (by rw [hA]; simp)⟩
    have hQ0 : T.Adj q1 0 ∧ T.Adj q2 0 ∧ T.Adj q3 0 :=
      ⟨adj_of_mem_inNbr (by rw [hBq']; simp),
       adj_of_mem_inNbr (by rw [hBq']; simp),
       adj_of_mem_inNbr (by rw [hBq']; simp)⟩
    rcases hq_cyc with ⟨hq12a, hq23a, hq31a⟩ | ⟨hq13a, hq32a, hq21a⟩
    · have hmap : mapDigraph T e = T7_cc_fwd := by
        apply eq_of_tournament_le (isTournament_mapDigraph hT.1 e) isTournament_T7_cc_fwd
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp [T7_cc_fwd] at huv
        all_goals simp [mapDigraph, he0, he1, he2, he3, he4, he5, he6]
        all_goals first
          | exact h0A.1 | exact h0A.2.1 | exact h0A.2.2
          | exact hQ0.1 | exact hQ0.2.1 | exact hQ0.2.2
          | exact hac1 | exact hac2 | exact hac3
          | exact hq12a | exact hq23a | exact hq31a
          | exact hq1m.1 | exact hq2m.1 | exact hq3m.1
          | exact hab_cross _ _ (by simp) (by simp) (Or.inl ⟨rfl, hq12.symm⟩)
          | exact hab_cross _ _ (by simp) (by simp) (Or.inl ⟨rfl, hq13.symm⟩)
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, hq12⟩))
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, hq23.symm⟩))
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inr ⟨rfl, hq13⟩))
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inr ⟨rfl, hq23⟩))
      rw [hmap]; exact hasHamiltonDecomp_T7_cc_fwd
    · have hmap : mapDigraph T e = T7_cc_rev := by
        apply eq_of_tournament_le (isTournament_mapDigraph hT.1 e) isTournament_T7_cc_rev
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp [T7_cc_rev] at huv
        all_goals simp [mapDigraph, he0, he1, he2, he3, he4, he5, he6]
        all_goals first
          | exact h0A.1 | exact h0A.2.1 | exact h0A.2.2
          | exact hQ0.1 | exact hQ0.2.1 | exact hQ0.2.2
          | exact hac1 | exact hac2 | exact hac3
          | exact hq13a | exact hq32a | exact hq21a
          | exact hq1m.1 | exact hq2m.1 | exact hq3m.1
          | exact hab_cross _ _ (by simp) (by simp) (Or.inl ⟨rfl, hq12.symm⟩)
          | exact hab_cross _ _ (by simp) (by simp) (Or.inl ⟨rfl, hq13.symm⟩)
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, hq12⟩))
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, hq23.symm⟩))
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inr ⟨rfl, hq13⟩))
          | exact hab_cross _ _ (by simp) (by simp) (Or.inr (Or.inr ⟨rfl, hq23⟩))
      rw [hmap]; exact hasHamiltonDecomp_T7_cc_rev
  · -- Case 2: `A` is a 3-cycle, `B` is transitive (`T7_ct`)
    exact hasHamiltonDecomp_fin7_ct hT (hA0.trans hAeq.symm) (hB0.trans hBeq.symm)
      ha12 ha13 ha23 hb12 hb13 hb23 hac1 hac2 hac3 hbt1 hbt2 hbt3
  · -- Case 3: `A` is transitive, `B` is a 3-cycle (reduce to Case 2 by arc reversal!)
    apply hasHamiltonDecomp_of_rev
    have hTrev : IsRegularTournament (revDigraph T) := isRegularTournament_rev hT
    have hArev : outNbr (revDigraph T) 0 = {b3, b2, b1} := by
      have : outNbr (revDigraph T) 0 = inNbr T 0 := by
        ext w; simp only [outNbr, inNbr, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [this, hB0.trans hBeq.symm]; ext w; simp; tauto
    have hBrev : inNbr (revDigraph T) 0 = {a3, a2, a1} := by
      have : inNbr (revDigraph T) 0 = outNbr T 0 := by
        ext w; simp only [outNbr, inNbr, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [this, hA0.trans hAeq.symm]; ext w; simp; tauto
    exact hasHamiltonDecomp_fin7_ct hTrev hArev hBrev
      hb23.symm hb13.symm hb12.symm ha23.symm ha13.symm ha12.symm
      hbc2 hbc1 hbc3 hat2 hat1 hat3
  · -- Case 4: Both `A` and `B` are transitive (`T7_tt`)
    have hA : outNbr T 0 = {a1, a2, a3} := hA0.trans hAeq.symm
    have hB : inNbr T 0 = {b1, b2, b3} := hB0.trans hBeq.symm
    have hdisj := outNbr_disjoint_inNbr hT.1 0
    have h0A : T.Adj 0 a1 ∧ T.Adj 0 a2 ∧ T.Adj 0 a3 :=
      ⟨adj_of_mem_outNbr (by rw [hA]; simp),
       adj_of_mem_outNbr (by rw [hA]; simp),
       adj_of_mem_outNbr (by rw [hA]; simp)⟩
    have hB0' : T.Adj b1 0 ∧ T.Adj b2 0 ∧ T.Adj b3 0 :=
      ⟨adj_of_mem_inNbr (by rw [hB]; simp),
       adj_of_mem_inNbr (by rw [hB]; simp),
       adj_of_mem_inNbr (by rw [hB]; simp)⟩
    have hb1_ne0 : b1 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hB0'.1)
    have hb2_ne0 : b2 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hB0'.2.1)
    have hb3_ne0 : b3 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ hB0'.2.2)
    have ha1_ne0 : a1 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ h0A.1)
    have ha2_ne0 : a2 ≠ 0 := fun h => tournament_irrefl hT.1 0 (h ▸ h0A.2.1)
    have hAB : ∀ a ∈ ({a1, a2, a3} : Finset (Fin 7)),
        ∀ b ∈ ({b1, b2, b3} : Finset (Fin 7)), a ≠ b := fun a ha b hb hab =>
      Finset.disjoint_left.mp hdisj (by rw [hA]; exact ha) (by rw [hB, hab]; exact hb)
    -- `b1` beats `0, b2, b3` -> every `a ∈ A` beats `b1`
    have hb1_eq : outNbr T b1 = {0, b2, b3} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0'.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt3⟩
      · rw [(hdeg b1).1, Finset.card_insert_of_notMem (by simp [hb2_ne0.symm, hb3_ne0.symm]),
          Finset.card_insert_of_notMem (by simp [hb23]), Finset.card_singleton]
    have hA_to_b1 : ∀ a ∈ ({a1, a2, a3} : Finset (Fin 7)), T.Adj a b1 := by
      intro a ha
      rcases hT.1.2 a b1 (hAB a ha b1 (by simp)) with h | h
      · exact h
      · exfalso
        have hm : a ∈ outNbr T b1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hb1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm0 | hm2 | hm3
        · have ha0 : T.Adj 0 a := adj_of_mem_outNbr (by rw [hA]; exact ha)
          exact tournament_irrefl hT.1 0 (hm0 ▸ ha0)
        · exact hAB a ha b2 (by simp) hm2
        · exact hAB a ha b3 (by simp) hm3
    -- `a3` loses to `0, a1, a2` -> `a3` beats every `b ∈ B`
    have ha3_eq : inNbr T a3 = {0, a1, a2} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0A.2.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat3⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat2⟩
      · rw [(hdeg a3).2, Finset.card_insert_of_notMem (by simp [ha1_ne0.symm, ha2_ne0.symm]),
          Finset.card_insert_of_notMem (by simp [ha12]), Finset.card_singleton]
    have ha3_to_B : ∀ b ∈ ({b1, b2, b3} : Finset (Fin 7)), T.Adj a3 b := by
      intro b hb
      rcases hT.1.2 a3 b (hAB a3 (by simp) b hb) with h | h
      · exact h
      · exfalso
        have hm : b ∈ inNbr T a3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [ha3_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm0 | hm1 | hm2
        · have hb0 : T.Adj b 0 := adj_of_mem_inNbr (by rw [hB]; exact hb)
          exact tournament_irrefl hT.1 0 (hm0 ▸ hb0)
        · exact hAB a1 (by simp) b hb hm1.symm
        · exact hAB a2 (by simp) b hb hm2.symm
    -- `a1` already beats `a2, a3, b1` -> `b2 → a1` and `b3 → a1`
    have ha1_eq : outNbr T a1 = {a2, a3, b1} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat3⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_to_b1 a1 (by simp)⟩
      · rw [(hdeg a1).1, Finset.card_insert_of_notMem (by simp [ha23, hAB a2 (by simp) b1 (by simp)]),
          Finset.card_insert_of_notMem (by simp [hAB a3 (by simp) b1 (by simp)]), Finset.card_singleton]
    have hb2_to_a1 : T.Adj b2 a1 := by
      rcases hT.1.2 b2 a1 (hAB a1 (by simp) b2 (by simp)).symm with h | h
      · exact h
      · exfalso
        have hm : b2 ∈ outNbr T a1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [ha1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hAB a2 (by simp) b2 (by simp) h1.symm
        · exact hAB a3 (by simp) b2 (by simp) h2.symm
        · exact hb12.symm h3
    have hb3_to_a1 : T.Adj b3 a1 := by
      rcases hT.1.2 b3 a1 (hAB a1 (by simp) b3 (by simp)).symm with h | h
      · exact h
      · exfalso
        have hm : b3 ∈ outNbr T a1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [ha1_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hAB a2 (by simp) b3 (by simp) h1.symm
        · exact hAB a3 (by simp) b3 (by simp) h2.symm
        · exact hb13.symm h3
    -- `b2` beats `0, b3, a1` -> `a2 → b2`; then `a2` beats `a3, b1, b2` -> `b3 → a2`!
    have hb2_eq : outNbr T b2 = {0, b3, a1} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0'.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2_to_a1⟩
      · rw [(hdeg b2).1, Finset.card_insert_of_notMem (by simp [hb3_ne0.symm, ha1_ne0.symm]),
          Finset.card_insert_of_notMem (by simp [(hAB a1 (by simp) b3 (by simp)).symm]),
          Finset.card_singleton]
    have ha2_to_b2 : T.Adj a2 b2 := by
      rcases hT.1.2 a2 b2 (hAB a2 (by simp) b2 (by simp)) with h | h
      · exact h
      · exfalso
        have hm : a2 ∈ outNbr T b2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hb2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact ha2_ne0 h1
        · exact hAB a2 (by simp) b3 (by simp) h2
        · exact ha12.symm h3
    have ha2_eq : outNbr T a2 = {a3, b1, b2} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_to_b1 a2 (by simp)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2_to_b2⟩
      · rw [(hdeg a2).1,
          Finset.card_insert_of_notMem (by simp [hAB a3 (by simp) b1 (by simp), hAB a3 (by simp) b2 (by simp)]),
          Finset.card_insert_of_notMem (by simp [hb12]), Finset.card_singleton]
    have hb3_to_a2 : T.Adj b3 a2 := by
      rcases hT.1.2 b3 a2 (hAB a2 (by simp) b3 (by simp)).symm with h | h
      · exact h
      · exfalso
        have hm : b3 ∈ outNbr T a2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [ha2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hAB a3 (by simp) b3 (by simp) h1.symm
        · exact hb13.symm h2
        · exact hb23.symm h3
    obtain ⟨e, he0, he1, he2, he3, he4, he5, he6⟩ :=
      equiv_of_partition7 hT.1 hA hB ha12 ha13 ha23 hb12 hb13 hb23
    apply hasHamiltonDecomp_of_mapDigraph e
    have hmap : mapDigraph T e = T7_tt := by
      apply eq_of_tournament_le (isTournament_mapDigraph hT.1 e) isTournament_T7_tt
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp [T7_tt] at huv
      all_goals simp [mapDigraph, he0, he1, he2, he3, he4, he5, he6]
      all_goals first
        | exact h0A.1 | exact h0A.2.1 | exact h0A.2.2
        | exact hB0'.1 | exact hB0'.2.1 | exact hB0'.2.2
        | exact hat1 | exact hat2 | exact hat3 | exact hbt1 | exact hbt2 | exact hbt3
        | exact hA_to_b1 a1 (by simp) | exact hA_to_b1 a2 (by simp)
        | exact ha3_to_B b1 (by simp) | exact ha3_to_B b2 (by simp) | exact ha3_to_B b3 (by simp)
        | exact hb2_to_a1 | exact hb3_to_a1 | exact ha2_to_b2 | exact hb3_to_a2
    rw [hmap]
    exact hasHamiltonDecomp_T7_tt

/-- Every prime-order circulant regular tournament has an explicit Hamilton decomposition via
additive shifts on `ZMod (2 * k + 1)`. -/
private lemma hasHamiltonDecomp_of_primeCirculant {k : ℕ} {T : Digraph (Fin (2 * k + 1))}
    (hT : IsRegularTournament T) (hcirc : IsPrimeCirculant T) : HasHamiltonDecomp T := by
  rcases hcirc with ⟨hp, e, hinv⟩
  have : Fact (2 * k + 1).Prime := ⟨hp⟩
  let T' : Digraph (ZMod (2 * k + 1)) := mapDigraph T e
  have hT' : IsRegularTournament T' := isRegularTournament_mapDigraph hT e
  have hT'_inv : ∀ x y c : ZMod (2 * k + 1), T'.Adj x y → T'.Adj (x + c) (y + c) := by
    intro x y c hxy
    have h := hinv (e.symm x) (e.symm y) c hxy
    simpa [T', mapDigraph] using h
  have hS_card : (outNbr T' 0).card = k := by
    have h := regular_degrees hT' 0
    rw [ZMod.card] at h
    omega
  let sEquiv : Fin k ≃ outNbr T' 0 := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  apply hasHamiltonDecomp_of_mapDigraph e
  have hcard_zmod : (Fintype.card (ZMod (2 * k + 1)) - 1) / 2 = k := by
    rw [ZMod.card]; omega
  refine ⟨fun i => Equiv.addRight (sEquiv (Fin.cast hcard_zmod i)).val, ?_, ?_⟩
  · intro i
    let d : ZMod (2 * k + 1) := (sEquiv (Fin.cast hcard_zmod i)).val
    have hd_mem : d ∈ outNbr T' 0 := (sEquiv (Fin.cast hcard_zmod i)).property
    have hd_adj : T'.Adj 0 d := (Finset.mem_filter.mp hd_mem).2
    have hd_ne0 : d ≠ 0 := fun h => tournament_irrefl hT'.1 0 (h ▸ hd_adj)
    have hnofix : ∀ x : ZMod (2 * k + 1), Equiv.addRight d x ≠ x := by
      intro x hx
      have : x + d = x := hx
      exact hd_ne0 (add_left_cancel (this.trans (add_zero x).symm))
    have hcyc : (Equiv.addRight d).IsCycle := by
      apply isCycle_of_transitive_orbit hnofix 0
      intro x
      refine ⟨(x * d⁻¹).val, ?_⟩
      have hpow : ∀ n : ℕ, ((Equiv.addRight d) ^ n) (0 : ZMod (2 * k + 1)) = (n : ZMod (2 * k + 1)) * d := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          change ((m : ZMod (2 * k + 1)) * d) + d = ((m + 1 : ℕ) : ZMod (2 * k + 1)) * d
          push_cast
          ring
      rw [hpow, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd_ne0]
    refine ⟨hcyc, hnofix, fun x => ?_⟩
    have h := hT'_inv 0 d x hd_adj
    change T'.Adj x (x + d)
    simpa [add_comm] using h
  · intro u v huv
    have hdiff : T'.Adj 0 (v - u) := by
      have h := hT'_inv u v (-u) huv
      simpa [sub_eq_add_neg] using h
    have hmem : v - u ∈ outNbr T' 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
    let idx : Fin k := sEquiv.symm ⟨v - u, hmem⟩
    refine ⟨Fin.cast hcard_zmod.symm idx, ?_, ?_⟩
    · simp only [Fin.cast_cast, Fin.cast_eq_self]
      change u + (sEquiv (sEquiv.symm ⟨v - u, hmem⟩)).val = v
      rw [Equiv.apply_symm_apply]
      ring
    · intro j hj
      have hj' : (sEquiv (Fin.cast hcard_zmod j)).val = v - u := by
        have : u + (sEquiv (Fin.cast hcard_zmod j)).val = v := hj
        exact eq_sub_of_add_eq' this
      have heq_sub : sEquiv (Fin.cast hcard_zmod j) = ⟨v - u, hmem⟩ := Subtype.ext hj'
      have heq_fin : Fin.cast hcard_zmod j = idx := by
        apply sEquiv.injective
        simpa [idx] using heq_sub
      ext
      simpa using congrArg Fin.val heq_fin

/-- Exact count of internal arcs inside a subset `S` of a tournament. -/
private lemma tournament_internal_arcs_double {V : Type*} [Fintype V] {T : Digraph V} (hT : IsTournament T)
    (S : Finset V) :
    2 * ∑ v ∈ S, (S.filter (fun u => T.Adj u v)).card = S.card * (S.card - 1) := by
  have hsum : ∑ v ∈ S, (S.filter (fun u => T.Adj u v)).card =
      ((S ×ˢ S).filter (fun p : V × V => T.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    congr 1; ext v
    rw [Finset.card_filter]
  have hswap : ((S ×ˢ S).filter (fun p : V × V => T.Adj p.1 p.2)).card =
      ((S ×ˢ S).filter (fun p : V × V => T.Adj p.2 p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hdisj : Disjoint ((S ×ˢ S).filter (fun p : V × V => T.Adj p.1 p.2))
      ((S ×ˢ S).filter (fun p : V × V => T.Adj p.2 p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hT.1 p.1 p.2 (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion : ((S ×ˢ S).filter (fun p : V × V => T.Adj p.1 p.2)) ∪
      ((S ×ˢ S).filter (fun p : V × V => T.Adj p.2 p.1)) =
      (S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨hmem, hadj⟩ | ⟨hmem, hadj⟩)
      · exact ⟨hmem, fun heq => tournament_irrefl hT p.1 (heq ▸ hadj)⟩
      · exact ⟨hmem, fun heq => tournament_irrefl hT p.1 (heq ▸ hadj)⟩
    · rintro ⟨hmem, hne⟩
      rcases hT.2 p.1 p.2 hne with h | h
      · exact Or.inl ⟨hmem, h⟩
      · exact Or.inr ⟨hmem, h⟩
  have hoffdiag : ((S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)).card = S.card * (S.card - 1) := by
    have hdiag : ((S ×ˢ S).filter (fun p : V × V => p.1 = p.2)).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p1 hp1 p2 hp2 h
        have e1 := (Finset.mem_filter.mp hp1).2
        have e2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro x hx
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hpart_eq : ((S ×ˢ S).filter (fun p : V × V => p.1 = p.2)) ∪
        ((S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)) = S ×ˢ S := by
      ext p; simp; tauto
    have hpart_disj : Disjoint ((S ×ˢ S).filter (fun p : V × V => p.1 = p.2))
        ((S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsplit := congrArg Finset.card hpart_eq
    rw [Finset.card_union_of_disjoint hpart_disj, hdiag, Finset.card_product] at hsplit
    have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    omega
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hswap, hoffdiag] at hc
  rw [hsum]
  omega

/-- Every regular tournament on `n = 2 * k + 1 ≥ 15` vertices (`k ≥ 7`) is a
`(1/64, 1/4)`-robust outexpander. -/
private lemma isRobustOutexpander64_of_regular {k : ℕ} (hk : 7 ≤ k) {T : Digraph (Fin (2 * k + 1))}
    (hT : IsRegularTournament T) : IsRobustOutexpander64 T := by
  intro S hlow hhigh
  let n : ℕ := 2 * k + 1
  change n ≤ 4 * S.card at hlow
  change 4 * S.card ≤ 3 * n at hhigh
  set R : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter (fun v : Fin (2 * k + 1) => n ≤ 64 * (S.filter (fun u => T.Adj u v)).card)
  set A : Finset (Fin (2 * k + 1)) := S ∩ R
  set U : Finset (Fin (2 * k + 1)) := S \ R
  set B : Finset (Fin (2 * k + 1)) := R \ S
  set W : Finset (Fin (2 * k + 1)) := (Finset.univ \ S) \ R
  -- Step 1: Bound `U = S \ R` via internal arcs of `U`
  have hU_bound : 64 * U.card * (U.card - 1) ≤ 2 * U.card * n := by
    have hint := tournament_internal_arcs_double hT.1 U
    have hle : ∑ v ∈ U, (U.filter (fun u => T.Adj u v)).card ≤
        ∑ v ∈ U, (S.filter (fun u => T.Adj u v)).card := by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have hmul : 64 * ∑ v ∈ U, (S.filter (fun u => T.Adj u v)).card ≤ U.card * n := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ U, 64 * (S.filter (fun u => T.Adj u v)).card
          ≤ ∑ _v ∈ U, n := by
            apply Finset.sum_le_sum
            intro v hv
            have hnotR : v ∉ R := (Finset.mem_sdiff.mp hv).2
            have hlt : 64 * (S.filter (fun u => T.Adj u v)).card < n := by
              by_contra hge
              exact hnotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
            exact Nat.le_of_lt hlt
        _ = U.card * n := by simp
    calc 64 * U.card * (U.card - 1)
        = 64 * (2 * ∑ v ∈ U, (U.filter (fun u => T.Adj u v)).card) := by
          rw [hint]; ring
      _ = 2 * (64 * ∑ v ∈ U, (U.filter (fun u => T.Adj u v)).card) := by ring
      _ ≤ 2 * (64 * ∑ v ∈ U, (S.filter (fun u => T.Adj u v)).card) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 64 hle)
      _ ≤ 2 * (U.card * n) := Nat.mul_le_mul_left 2 hmul
      _ = 2 * U.card * n := by ring
  have hU_lin : 64 * U.card ≤ 2 * n + 64 := by
    by_cases hU0 : U.card = 0
    · simp [hU0]
    · have hpos : 0 < U.card := Nat.pos_of_ne_zero hU0
      have h1 : U.card * (64 * (U.card - 1)) ≤ U.card * (2 * n) := by
        calc U.card * (64 * (U.card - 1)) = 64 * U.card * (U.card - 1) := by ring
          _ ≤ 2 * U.card * n := hU_bound
          _ = U.card * (2 * n) := by ring
      have h2 : 64 * (U.card - 1) ≤ 2 * n := Nat.le_of_mul_le_mul_left h1 hpos
      omega
  have hA_card : A.card + U.card = S.card := Finset.card_inter_add_card_sdiff S R
  -- Step 2: Count arcs from `S` to `univ \ S`
  have htotal_S : ∑ v : Fin (2 * k + 1), (S.filter (fun u => T.Adj u v)).card = S.card * k := by
    have h1 : ∑ v : Fin (2 * k + 1), (S.filter (fun u => T.Adj u v)).card =
        ∑ u ∈ S, (outNbr T u).card := by
      simp_rw [Finset.card_filter, outNbr, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    calc ∑ u ∈ S, (outNbr T u).card = ∑ _u ∈ S, k := by
          apply Finset.sum_congr rfl
          intro u _; exact (regular_outdeg_eq hT u).1
      _ = S.card * k := by simp
  have hsplit_univ : ∑ v : Fin (2 * k + 1), (S.filter (fun u => T.Adj u v)).card =
      (∑ v ∈ S, (S.filter (fun u => T.Adj u v)).card) +
      (∑ v ∈ Finset.univ \ S, (S.filter (fun u => T.Adj u v)).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hSle : S.card ≤ n := by simpa [n] using Finset.card_le_univ S
  have hout_exact : 2 * ∑ v ∈ Finset.univ \ S, (S.filter (fun u => T.Adj u v)).card =
      S.card * (n - S.card) := by
    have hintS := tournament_internal_arcs_double hT.1 S
    have h1 : 2 * (S.card * k) = S.card * (n - 1) := by
      have : n - 1 = 2 * k := by omega
      rw [this]; ring
    have h2 : S.card * (n - 1) = S.card * (S.card - 1) + S.card * (n - S.card) := by
      by_cases hS0 : S.card = 0
      · simp [hS0]
      · zify [hSle, Nat.one_le_iff_ne_zero.mpr hS0, show 1 ≤ n by omega]
        ring
    linarith
  -- Split `univ \ S` into `B = R \ S` and `W = (univ \ S) \ R`
  have hBW_eq : Finset.univ \ S = B ∪ W := by
    ext v; simp [B, W]; tauto
  have hBW_disj : Disjoint B W := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1
  have hB_upper : ∑ v ∈ B, (S.filter (fun u => T.Adj u v)).card ≤ B.card * S.card := by
    calc ∑ v ∈ B, (S.filter (fun u => T.Adj u v)).card
        ≤ ∑ _v ∈ B, S.card := Finset.sum_le_sum (fun v _ => Finset.card_filter_le _ _)
      _ = B.card * S.card := by simp
  have hW_upper : 64 * ∑ v ∈ W, (S.filter (fun u => T.Adj u v)).card ≤ (n - S.card) * n := by
    have hW_card : W.card ≤ n - S.card := by
      have h1 : W ⊆ Finset.univ \ S := Finset.sdiff_subset
      have h2 : W.card ≤ (Finset.univ \ S).card := Finset.card_le_card h1
      have h3 : (Finset.univ \ S).card = n - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      exact h2.trans_eq h3
    rw [Finset.mul_sum]
    calc ∑ v ∈ W, 64 * (S.filter (fun u => T.Adj u v)).card
        ≤ ∑ _v ∈ W, n := by
          apply Finset.sum_le_sum
          intro v hv
          have hnotR : v ∉ R := (Finset.mem_sdiff.mp hv).2
          have hlt : 64 * (S.filter (fun u => T.Adj u v)).card < n := by
            by_contra hge
            exact hnotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
          exact Nat.le_of_lt hlt
      _ = W.card * n := by simp
      _ ≤ (n - S.card) * n := Nat.mul_le_mul_right n hW_card
  have hB_lower : 64 * (S.card * (n - S.card)) ≤ 128 * (S.card * B.card) + 2 * ((n - S.card) * n) := by
    have hsumBW : ∑ v ∈ Finset.univ \ S, (S.filter (fun u => T.Adj u v)).card =
        (∑ v ∈ B, (S.filter (fun u => T.Adj u v)).card) +
        (∑ v ∈ W, (S.filter (fun u => T.Adj u v)).card) := by
      rw [hBW_eq, Finset.sum_union hBW_disj]
    have hB_mul : 128 * ∑ v ∈ B, (S.filter (fun u => T.Adj u v)).card ≤ 128 * (S.card * B.card) := by
      calc 128 * ∑ v ∈ B, (S.filter (fun u => T.Adj u v)).card
          ≤ 128 * (B.card * S.card) := Nat.mul_le_mul_left 128 hB_upper
        _ = 128 * (S.card * B.card) := by ring
    linarith
  -- Step 3: Combine `|R| = |A| + |B|` and finish by concavity on `[n/4, 3n/4]` for `n ≥ 15`
  have hR_card : R.card = A.card + B.card := by
    have h1 : R = A ∪ B := by ext v; simp [A, B]; tauto
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).1
    rw [h1, Finset.card_union_of_disjoint hd]
  have hS_pos : 0 < S.card := by omega
  change 64 * S.card + n ≤ 64 * R.card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * S.card by omega)
  have hn15_nat : 15 ≤ n := by omega
  zify [hSle] at hlow hhigh hU_lin hA_card hB_lower hR_card hn15_nat ⊢
  have hSA : (128 : ℤ) * S.card * S.card - 4 * S.card * n - 128 * S.card ≤
      128 * S.card * A.card := by
    nlinarith [hU_lin, hA_card]
  have hSR : (128 : ℤ) * S.card * S.card + 64 * S.card * (n - S.card) -
      2 * (n - S.card) * n - 4 * S.card * n - 128 * S.card ≤ 128 * S.card * R.card := by
    nlinarith [hSA, hB_lower, hR_card]
  have hquad : (0 : ℤ) ≤ 64 * S.card * (n - S.card) - 2 * (n - S.card) * n -
      6 * S.card * n - 128 * S.card := by
    have hprod : (0 : ℤ) ≤ (4 * (S.card : ℤ) - n) * (3 * n - 4 * S.card) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod, hn15_nat, hlow, hhigh]
  nlinarith [hSR, hquad]

private lemma hasHamiltonDecomp_fin_odd (hSmall : H1) (hVT : H2) (hGeneral : H3) :
    ∀ k : ℕ, ∀ T' : Digraph (Fin (2 * k + 1)), IsRegularTournament T' → HasHamiltonDecomp T'
  | 0, T', hT' => hasHamiltonDecomp_fin1 T' hT'.1
  | 1, T', hT' => hasHamiltonDecomp_fin3 T' hT'
  | 2, T', hT' => hasHamiltonDecomp_fin5 T' hT'
  | 3, T', hT' => hasHamiltonDecomp_fin7 T' hT'
  | 4, T', hT' => by
    by_cases hc : IsPrimeCirculant T'
    · exact hasHamiltonDecomp_of_primeCirculant hT' hc
    · exact hSmall 4 (Or.inl rfl) T' hT' hc
  | 5, T', hT' => by
    by_cases hc : IsPrimeCirculant T'
    · exact hasHamiltonDecomp_of_primeCirculant hT' hc
    · exact hSmall 5 (Or.inr (Or.inl rfl)) T' hT' hc
  | 6, T', hT' => by
    by_cases hc : IsPrimeCirculant T'
    · exact hasHamiltonDecomp_of_primeCirculant hT' hc
    · exact hSmall 6 (Or.inr (Or.inr rfl)) T' hT' hc
  | k' + 7, T', hT' => by
    by_cases hvt : IsVertexTransitive T'
    · by_cases hc : IsPrimeCirculant T'
      · exact hasHamiltonDecomp_of_primeCirculant hT' hc
      · exact hVT (k' + 7) (by omega) T' hT' hvt hc
    · exact hGeneral (k' + 7) (by omega) T' hT' hvt
        (isRobustOutexpander64_of_regular (by omega) hT')

end Helpers

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_kelly_regular_tournament_hamilton_decomposition.main := by
  intro hSmall hVT hGeneral V _ T hT
  change HasHamiltonDecomp T
  rcases regular_card_zero_or_odd hT with h0 | ⟨k, hk⟩
  · exact hasHamiltonDecomp_card_zero T h0
  · let e : V ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq hk
    exact hasHamiltonDecomp_of_mapDigraph e
      (hasHamiltonDecomp_fin_odd hSmall hVT hGeneral k (mapDigraph T e)
        (isRegularTournament_mapDigraph hT e))

end OMA.R_kelly_regular_tournament_hamilton_decomposition_R1
