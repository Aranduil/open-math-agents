import OMAStatements.S_e_topp54_solid_grid_tsp_c2
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- TOPP 54. Keep alternate vertices of a closed walk, then test whether
-- the skipped vertices can all be covered by common neighbours.
namespace OMA.R_e_topp54_solid_grid_tsp_c2_R1

open OMA.S_e_topp54_solid_grid_tsp_c2

open scoped Classical

-- Each slot accepts a finite set of values. Every slot must receive
-- a value, and each required value must occur at least once.
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] [Nonempty α] (n : ℕ) (U : Finset α) (A : Fin n → Finset α),
    ((∀ i, (A i).Nonempty) ∧
      ∀ T : Finset U, T.card ≤ (T.biUnion fun q =>
        Finset.univ.filter fun i => q.val ∈ A i).card) ↔
    ∃ y : ℕ → α, (∀ i : Fin n, y i.val ∈ A i) ∧ ∀ q ∈ U, ∃ i : Fin n, y i.val = q

-- Minimize the number n of two-edge slots subject to the Hall inequalities.
-- The constructive branch requires a polynomial machine to output the
-- interleaving, including a filling of the optimum. The decision branch
-- quantifies only over the projected sequence, with the original input code.
def H2 : Prop :=
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let interleave := fun (n : ℕ) (x y : ℕ → ℤ × ℤ) =>
    (List.range (2*n+1)).map fun i => if i % 2 = 0 then x (i/2) else y (i/2)
  let feasible := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    x n = x 0 ∧ (∀ i ≤ n, x i ∈ V) ∧ (∀ i : Fin n, (slots V x i.val).Nonempty) ∧
      ∀ T : Finset (skipped V n x), T.card ≤ (T.biUnion fun q =>
        Finset.univ.filter fun i : Fin n => q.val ∈ slots V x i.val).card
  (∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ L : List (ℤ × ℤ), L.Nodup → L ≠ [] → Connected4 L.toFinset → NoHoles L.toFinset →
      ∃ (n : ℕ) (x y : ℕ → ℤ × ℤ),
        (∀ m z, feasible L.toFinset m z → n ≤ m) ∧
        x n = x 0 ∧ (∀ i ≤ n, x i ∈ L.toFinset) ∧
        (∀ i : Fin n, y i.val ∈ slots L.toFinset x i.val) ∧
        (∀ q ∈ skipped L.toFinset n x, ∃ i : Fin n, y i.val = q) ∧
        g (encodePoints L) = encodePoints (interleave n x y)) ∨
  NPHard (fun s => ∃ (k : ℕ) (L : List (ℤ × ℤ)),
    s = (Nat.bits k).flatMap digit ++ [false, true] ++ encodePoints L ∧
    L.Nodup ∧ L ≠ [] ∧ Connected4 L.toFinset ∧ NoHoles L.toFinset ∧
    ∃ (n : ℕ) (x : ℕ → ℤ × ℤ), 2*n ≤ k ∧ feasible L.toFinset n x)

-- A walk of m edges is an indexed sequence on [0,m].
lemma indexed (V : Finset (ℤ × ℤ)) (m : ℕ) (g : ℕ → ℤ × ℤ) :
    IsCoveringTour V ((List.range (m+1)).map g) ↔
      g m = g 0 ∧ (∀ i ≤ m, g i ∈ V) ∧ (∀ p ∈ V, ∃ i ≤ m, g i = p) ∧
        ∀ i < m, Adj4 (g i) (g (i+1)) := by
  let W := (List.range (m+1)).map g
  have len : W.length = m+1 := by simp [W]
  have atIdx (i : ℕ) (hi : i < W.length) : W[i] = g i := by
    simp [W]
  have mem (q : ℤ × ℤ) : q ∈ W ↔ ∃ i ≤ m, g i = q := by
    simp [W]
  have ends : W.head? = W.getLast? ↔ g m = g 0 := by
    rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, len, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      atIdx, atIdx, Option.some.injEq, eq_comm]
  change IsCoveringTour V W ↔ _
  constructor
  · rintro ⟨_, e, valid, hit, path⟩
    refine ⟨ends.mp e, fun i hi => valid _ ((mem _).mpr ⟨i, hi, rfl⟩),
      fun p hp => (mem p).mp (hit p hp), ?_⟩
    intro i hi
    have h := path.getElem i (by omega)
    rwa [atIdx, atIdx] at h
  · rintro ⟨e, valid, hit, path⟩
    refine ⟨List.ne_nil_of_length_pos (by omega), ends.mpr e, ?_,
      fun p hp => (mem p).mpr (hit p hp), List.isChain_iff_getElem.mpr ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := (mem p).mp hp
      exact valid i hi
    · intro i hi
      rw [atIdx, atIdx]
      exact path i (by omega)

-- Parity alternates even when the walk crosses into negative coordinates.
lemma evenLength (m : ℕ) (g : ℕ → ℤ × ℤ) (e : g m = g 0)
    (path : ∀ i < m, Adj4 (g i) (g (i+1))) : m % 2 = 0 := by
  have parity (i : ℕ) (hi : i ≤ m) :
      ((g i).1 + (g i).2 - (g 0).1 - (g 0).2 - (i : ℤ)) % 2 = 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h := path i hi
      unfold Adj4 at h
      rw [abs_eq_max_neg, abs_eq_max_neg] at h
      specialize ih (by omega)
      omega
  have h := parity m le_rfl
  rw [e] at h
  omega

-- Repetition of the same pair of endpoints produces distinct slots.
lemma filling :
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let interleave := fun (n : ℕ) (x y : ℕ → ℤ × ℤ) =>
    (List.range (2*n+1)).map fun i => if i % 2 = 0 then x (i/2) else y (i/2)
  ∀ (V : Finset (ℤ × ℤ)) (n : ℕ) (x y : ℕ → ℤ × ℤ),
    IsCoveringTour V (interleave n x y) ↔
      x n = x 0 ∧ (∀ i ≤ n, x i ∈ V) ∧ (∀ i : Fin n, y i.val ∈ slots V x i.val) ∧
        ∀ q ∈ skipped V n x, ∃ i : Fin n, y i.val = q := by
  intro skipped slots interleave V n x y
  let g : ℕ → ℤ × ℤ := fun i => if i % 2 = 0 then x (i/2) else y (i/2)
  have ev (i : ℕ) : g (2*i) = x i := by
    simp [g]
  have od (i : ℕ) : g (2*i+1) = y i := by
    unfold g
    rw [if_neg (by omega), show (2*i+1)/2 = i by omega]
  have mid (i : ℕ) : y i ∈ slots V x i ↔
      y i ∈ V ∧ Adj4 (x i) (y i) ∧ Adj4 (y i) (x (i+1)) := Finset.mem_filter
  rw [show interleave n x y = (List.range (2*n+1)).map g from rfl, indexed, ev, show g 0 = x 0 from ev 0]
  constructor
  · rintro ⟨e, valid, hit, path⟩
    refine ⟨e, fun i hi => (ev i) ▸ valid (2*i) (by omega), ?_, ?_⟩
    · intro i
      have a := path (2*i.val) (by omega)
      have b := path (2*i.val+1) (by omega)
      have c := valid (2*i.val+1) (by omega)
      rw [ev, od] at a
      rw [od, show 2*i.val+1+1 = 2*(i.val+1) by omega, ev] at b
      rw [od] at c
      exact (mid _).mpr ⟨c, a, b⟩
    · intro q hq
      obtain ⟨hv, hx⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨i, hi, rfl⟩ := hit q hv
      rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with hi' | hi'
      · exact (hx (Finset.mem_image.mpr ⟨i/2, Finset.mem_range.mpr (by omega),
          (ev _).symm.trans (congrArg g hi'.symm)⟩)).elim
      · exact ⟨⟨i/2, by omega⟩, (od _).symm.trans (congrArg g hi'.symm)⟩
  · rintro ⟨e, valid, fill, hit⟩
    have step (i : ℕ) (hi : i < n) := (mid i).mp (fill ⟨i, hi⟩)
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
      · rw [ev]
        exact valid j (by omega)
      · rw [od]
        exact (step j (by omega)).1
    · intro q hq
      by_cases h : q ∈ (Finset.range (n+1)).image x
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        have := Finset.mem_range.mp hj
        exact ⟨2*j, by omega, ev _⟩
      · obtain ⟨i, rfl⟩ := hit q (Finset.mem_sdiff.mpr ⟨hq, h⟩)
        exact ⟨2*i.val+1, by omega, od _⟩
    · intro i hi
      obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
      · rw [ev, od]
        exact (step j (by omega)).2.1
      · rw [od, show 2*j+1+1 = 2*(j+1) by omega, ev]
        exact (step j (by omega)).2.2

-- Every closed walk admits this indexing, including a one-point tour.
lemma splitWalk (V : Finset (ℤ × ℤ)) (W : List (ℤ × ℤ)) (hw : IsCoveringTour V W) :
    ∃ (n : ℕ) (x y : ℕ → ℤ × ℤ), W.length = 2*n+1 ∧
      W = (List.range (2*n+1)).map fun i => if i % 2 = 0 then x (i/2) else y (i/2) := by
  let m := W.length - 1
  have pos := List.length_pos_of_ne_nil hw.1
  have len : W.length = m+1 := by omega
  let g := fun i => W.getD i (0, 0)
  have he : W = (List.range (m+1)).map g := by
    apply List.ext_getElem (by simp [len])
    intro i hi _
    rw [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem W (0, 0) hi).symm
  have hw' := (indexed V m g).mp (he ▸ hw)
  have par := evenLength m g hw'.1 hw'.2.2.2
  have hm : 2*(m/2) = m := by omega
  refine ⟨m/2, fun i => g (2*i), fun i => g (2*i+1), by omega, ?_⟩
  rw [hm]
  refine he.trans (congrArg (fun f => (List.range (m+1)).map f) ?_)
  funext i
  dsimp only
  split
  · exact congrArg g (by omega)
  · exact congrArg g (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_e_topp54_solid_grid_tsp_c2.main := by
  intro hall result
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let interleave := fun (n : ℕ) (x y : ℕ → ℤ × ℤ) =>
    (List.range (2*n+1)).map fun i => if i % 2 = 0 then x (i/2) else y (i/2)
  let feasible := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    x n = x 0 ∧ (∀ i ≤ n, x i ∈ V) ∧ (∀ i : Fin n, (slots V x i.val).Nonempty) ∧
      ∀ T : Finset (skipped V n x), T.card ≤ (T.biUnion fun q =>
        Finset.univ.filter fun i : Fin n => q.val ∈ slots V x i.val).card
  have project (V : Finset (ℤ × ℤ)) (W : List (ℤ × ℤ)) (hw : IsCoveringTour V W) :
      ∃ (n : ℕ) (x : ℕ → ℤ × ℤ), W.length = 2*n+1 ∧ feasible V n x := by
    obtain ⟨n, x, y, len, e⟩ := splitWalk V W hw
    rw [e] at hw
    obtain ⟨last, valid, use, hit⟩ := (filling V n x y).mp hw
    exact ⟨n, x, len, last, valid,
      (hall _ n (skipped V n x) (fun i => slots V x i.val)).mpr ⟨y, use, hit⟩⟩
  have expand (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) (hx : feasible V n x) :
      ∃ W, IsCoveringTour V W ∧ W.length = 2*n+1 := by
    obtain ⟨last, valid, ok⟩ := hx
    obtain ⟨y, use, hit⟩ := (hall _ n (skipped V n x) (fun i => slots V x i.val)).mp ok
    exact ⟨interleave n x y, (filling V n x y).mpr ⟨last, valid, use, hit⟩,
      by simp [interleave]⟩
  rcases result with ⟨g, poly, solve⟩ | hard
  · left
    refine ⟨g, poly, ?_⟩
    intro L nd ne conn solid
    obtain ⟨n, x, y, opt, last, valid, use, hit, output⟩ := solve L nd ne conn solid
    refine ⟨interleave n x y, output,
      (filling L.toFinset n x y).mpr ⟨last, valid, use, hit⟩, ?_⟩
    intro W hw
    obtain ⟨m, z, len, hz⟩ := project _ _ hw
    have := opt m z hz
    simp only [interleave, List.length_map, List.length_range]
    omega
  · right
    intro A hA
    obtain ⟨f, poly, red⟩ := hard A hA
    refine ⟨f, poly, fun s => (red s).trans ?_⟩
    constructor
    · rintro ⟨k, L, e, nd, ne, conn, solid, n, x, bound, hx⟩
      obtain ⟨W, hw, len⟩ := expand _ _ _ hx
      exact ⟨k, L, e, nd, ne, conn, solid, W, hw, by omega⟩
    · rintro ⟨k, L, e, nd, ne, conn, solid, W, hw, bound⟩
      obtain ⟨n, x, len, hx⟩ := project _ _ hw
      exact ⟨k, L, e, nd, ne, conn, solid, n, x, by omega, hx⟩

end OMA.R_e_topp54_solid_grid_tsp_c2_R1
