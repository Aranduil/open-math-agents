import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H3_R1

/-! Proof of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R3.H3.R1.H3`:
section 6 of L. Ghidelli, arXiv:1708.08502v2 (lines 1210-1211 and table 6.1), the charge bound for
a face of size 5, = Proposition 3.4 (i).

The statement is `def H3` of the parent reduction `...R3.H3.R1`, restated here against the locally
copied toolkit: a PCC embedding with rotation system `r`, every face of size at least three, every
vertex of positive curvature, a pentagon `sigma` on which the pairing does not vanish, the clause
that only vertices incident to `sigma` contribute, and table 6.1 row by row; the conclusion is
`c(sigma) >= 0.002`.

Notation of the proof.  `d` is a boundary dart of `sigma`, `g i = (faceSuccessor r)^[i] d`,
`v i = (g i).fst`, and `s i = faceSize r ((g i).symm)` is the face across the `i`-th boundary edge.
A corner `v i` of the pentagon has `v i`'s two boundary edges `g (i-1)` (incoming) and `g i`
(outgoing), so if it has degree three its face vector is `{5, s i, s (i-1)}`.  Call edge `i`
*counted* if `14 <= s i <= 19`.

The estimate.  Every corner carries at least the paper's `c1 = -21/4000` and every corner that is
not of type `(4,5,a)`, `14 <= a <= 19` (the paper's set `A`) carries a non-negative charge; a corner
of type `(3,5,a)`, `14 <= a <= 19` (the paper's set `B`) carries at least `479/12540`; a corner with
a `4` in its vector that is not in `A` carries at least the paper's `c2 = 943/108680`, and a
`(3,4,4,5)` corner to which rule `R(3,4,4,5)` applies carries exactly `149/6270`.  No two boundary
edges of the pentagon can both be counted at the same corner, so at most two of the five edges are
counted and the case analysis is on that number: with none counted every charge is non-negative and
the corner where the pairing is positive contributes `c2`; with one, either an endpoint is in `B`
(and `479/12540 + 4 c1 > 0.002`) or both endpoints are in `A`, which forces squares across the two
neighbouring edges and so two further corners with a `4`; with two counted edges the four endpoints
are in `A` and the fifth corner has a square across both of its edges, giving `(4,4,5)` or
`(3,4,4,5)` and `4 c1 + 149/6270 = 0.0027639 >= 0.002`.  That last case is the tight one, which is
why the three exact rows of table 6.1 are needed and the uniform bound `1/2 <= phi` is not enough.

One deviation from the paper, in our favour and recorded in the parent reduction's audit: the paper
caps a `(3,5,a)` corner at `a <= 19` using Table 2.1, which this statement does not supply.  It is
harmless, because the support row of table 6.1 forces the pairing to vanish at a `(3,5,a)` corner
with `a >= 20`: such a vertex has no `4` in its face vector and is not of the form `(3,5,a)` with
`14 <= a <= 19`.  So those corners contribute nothing from either endpoint of their edge and only
occupy a position of the boundary walk.

Everything before the section-6 material is the standard toolkit of this tree: the rotation and face
walks, the corner identity (the face vector of a boundary vertex of a face is the face itself plus
the faces across its two boundary edges at that vertex), the curvature layer
(`K(v) = 1 - deg(v)/2 + sum of the reciprocals of f(v)`, paper section 1.1) and the parity engine.
-/

namespace OMA.Sec6R3

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical

/-- `faceSize` only depends on the `faceSuccessor`-orbit (face) of a dart: it is constant along
every orbit, since the defining set `{e // SameCycle d e}` only changes by which `d` it is phrased
relative to, and `SameCycle` is an equivalence relation. Needed to transfer a face-size bound from
`d0` to any other dart `d`, `e` known to lie on the same face as `d0` (as in Lemma 2.2's proof). -/
theorem faceSize_eq_of_sameCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d d' : G.Dart)
    (h : (faceSuccessor rotation).SameCycle d d') :
    faceSize rotation d = faceSize rotation d' := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- `rotation` preserves the source vertex of every dart, since a dart and its
image under one application of `rotation` are always in the same cycle, hence
(by `hrot`) share the same source. This is the key structural fact used
throughout §2 of the paper (Lemmas 2.2/2.4/2.5): `rotation` only ever permutes
darts *within* a single vertex's star. -/
theorem rotation_preserves_fst {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (rotation d).fst = d.fst := by
  have h : rotation.SameCycle d (rotation d) := ⟨1, by simp⟩
  exact ((hrot d (rotation d)).mp h).symm

/-- The source of `faceSuccessor rotation d` is the *target* of `d`: walking one
step along the face boundary from dart `d` lands you at a dart leaving `d`'s
target vertex. This is the formal content of '`V^(f)(σ) = ⟨v1, v2, ...⟩` is the
sequence of darts' source vertices along the face orbit, and consecutive
entries are joined by a graph edge' used throughout §2. -/
theorem faceSuccessor_fst_eq_snd {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (faceSuccessor rotation d).fst = d.snd := by
  show (rotation d.symm).fst = d.snd
  rw [rotation_preserves_fst rotation hrot d.symm]
  rfl

/-- The forward orbit of any point under a permutation is itself a cycle: every two points
reachable from `a` are reachable from each other, and the orbit set is permutation-invariant.
General fact about `Equiv.Perm`, not specific to `faceSuccessor`; needed to extract an explicit
bounded power witness (`∃ k < faceSize d0, faceSuccessor^[k] d0 = d`) for two darts known to lie
on the same face, which Lemma 2.2's `7 ≤ |σ|` lower bound (paper lines 325-333) needs for its
cyclic-distance argument. -/
theorem orbit_isCycleOn {α : Type*} (f : Equiv.Perm α) (a : α) :
    f.IsCycleOn {x | f.SameCycle a x} := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx y hy => hx.symm.trans hy⟩
  · intro x hx
    exact Equiv.Perm.sameCycle_apply_right.mpr hx
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    exact ⟨f.symm y, Equiv.Perm.sameCycle_symm_apply_right.mpr hy, Equiv.apply_symm_apply f y⟩

/-- Specializes `orbit_isCycleOn` to a `Finset` (via `classical` for membership decidability)
and identifies its cardinality with `faceSize`: the Finset of darts sharing a face with `d0` has
exactly `faceSize rotation d0` elements, and `faceSuccessor rotation` cycles on it. -/
theorem faceSuccessor_orbit_isCycleOn {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) :
    ∃ S : Finset G.Dart, (↑S : Set G.Dart) = {x | (faceSuccessor rotation).SameCycle d0 x} ∧
      S.card = faceSize rotation d0 := by
  classical
  refine ⟨Finset.univ.filter (fun x => (faceSuccessor rotation).SameCycle d0 x), ?_, ?_⟩
  · ext x; simp
  · show (Finset.univ.filter (fun x => (faceSuccessor rotation).SameCycle d0 x)).card =
      faceSize rotation d0
    unfold faceSize
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Cyclic-distance comparison** (companion to `exists_iterate_eq_of_sameCycle`, also needed
for Lemma 2.2's `j`-indexed case split): two powers of `faceSuccessor rotation` applied to `d0`
agree iff their exponents are congruent mod the face size. Lets the paper's 'WLOG `2 ≤ j ≤
|σ|/2 + 1`' relabeling of the cyclic gap between two boundary positions be formalized as ordinary
`Nat.ModEq` arithmetic on the explicit exponents `k1`, `k2` from `exists_iterate_eq_of_sameCycle`.
-/
theorem iterate_eq_iterate_iff_modEq {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) (k1 k2 : ℕ) :
    (faceSuccessor rotation)^[k1] d0 = (faceSuccessor rotation)^[k2] d0 ↔
      k1 ≡ k2 [MOD faceSize rotation d0] := by
  obtain ⟨S, hSeq, hScard⟩ := faceSuccessor_orbit_isCycleOn rotation d0
  have hcyc : (faceSuccessor rotation).IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d0
  have hd0mem : d0 ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  rw [hcyc.pow_apply_eq_pow_apply hd0mem, hScard]

/-- `rotation`'s orbit of `d`, via `hrot`'s defining property (`IsPCC`'s axiom that the darts
based at a common vertex form a single `rotation`-orbit), is exactly the `Finset` of darts based
at `d.fst`, with cardinality `deg(d.fst)`. The `rotation`-analogue of
`faceSuccessor_orbit_isCycleOn` from `scratch-orbit-position.lean`. -/
theorem rotation_orbit_isCycleOn {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    ∃ S : Finset G.Dart, (↑S : Set G.Dart) = {x | rotation.SameCycle d x} ∧
      S.card = Nat.card (G.neighborSet d.fst) := by
  classical
  refine ⟨Finset.univ.filter (fun x => x.fst = d.fst), ?_, ?_⟩
  · ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [hrot d x, eq_comm]
  · rw [SimpleGraph.dart_fst_fiber_card_eq_degree, Nat.card_eq_fintype_card,
      G.card_neighborSet_eq_degree]

/-- **New general infrastructure, needed for Lemma 2.4's case 1 (and beyond):** two iterates of
`rotation` starting from a common dart `d` agree iff their exponents are congruent mod `deg(d.fst)`.
The `rotation`-analogue of `iterate_eq_iterate_iff_modEq` from `scratch-orbit-position.lean` (there
proved for `faceSuccessor`/face-orbits; here for `rotation`/vertex-stars). Lets later reasoning
conclude, e.g., that a triangle's boundary dart at a degree-≥3 vertex `v`, the next dart in rotation
order, and the one after that, are pairwise distinct — without re-deriving it from endpoints or
sizes every time. -/
theorem rotation_iterate_eq_iterate_iff_modEq {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) (i j : ℕ) :
    rotation^[i] d = rotation^[j] d ↔ i ≡ j [MOD Nat.card (G.neighborSet d.fst)] := by
  obtain ⟨S, hSeq, hScard⟩ := rotation_orbit_isCycleOn rotation hrot d
  have hcyc : rotation.IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d
  have hdmem : d ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  rw [hcyc.pow_apply_eq_pow_apply hdmem, hScard]

/-- The walk `k ↦ dσk` built by `lemma_2_4_case2_induction_exact` (its `dσk = (faceSuccessor
rotation)^[k] dσ` conjunct) lies on `σ`'s own `faceSuccessor`-orbit, so it closes up after
exactly `faceSize rotation dσ` steps: `(faceSuccessor rotation)^[faceSize rotation dσ] dσ = dσ`.
Pure cycle-structure fact (`iterate_eq_iterate_iff_modEq` applied to the trivial congruence
`faceSize dσ ≡ 0 [MOD faceSize dσ]`) — this is what turns 'every `k` gives *a* valid vertex' into
'the walk visits exactly `faceSize dσ` distinct vertices before returning to the start', the
finite-cycle fact Lemma 2.4 case 2's induction needs to conclude 'every boundary vertex of `σ`
has face-vector `(4,4,|σ|)`' (not just infinitely many `k`'s worth of *a* valid vertex, which
could in principle revisit a shorter sub-cycle). -/
theorem dσ_returns_after_faceSize {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (dσ : G.Dart) :
    (faceSuccessor rotation)^[faceSize rotation dσ] dσ = dσ := by
  have hmod : faceSize rotation dσ ≡ 0 [MOD faceSize rotation dσ] :=
    Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h := (iterate_eq_iterate_iff_modEq rotation dσ (faceSize rotation dσ) 0).mpr hmod
  simpa using h

/-- Iterating `faceSuccessor` from `d0` never leaves `d0`'s own `faceSuccessor`-orbit: the
`Function.iterate`/`SameCycle` bridge needed to transfer `faceSize` from `dσ` to every point the
induction below visits. `SameCycle` unfolds to an integer power (`∃ i : ℤ, (f^i) x = y`); the
natural-number `k` iterate is exactly the case `i = k`. -/
theorem sameCycle_iterate {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) (k : ℕ) :
    (faceSuccessor rotation).SameCycle d0 ((faceSuccessor rotation)^[k] d0) :=
  ⟨(k : ℤ), by simp [zpow_natCast, Equiv.Perm.coe_pow]⟩

/-! ## Lemma 2.4, case 4 (paper lines 397-418): `f(v)=f(v')=(3,3,3,|σ|)`, the antiprism case.

Both `v` and `v'` have degree 4, with the edge `vv'` (`d0`) bordered by two triangles (`htri1`,
`htri2`), plus one more triangle each (`τ3` at `v`, `τ0` at `v'`) and the big face `σ`/`σ'`. The
paper's '2 similar subcases' are exactly the two possible cyclic positions of the extra triangle
relative to `σ` at `v` (and symmetrically at `v'`): going around `v` in `rotation`-order starting
from `d0`, the 4 darts are `d0, rotation d0, rotation² d0, rotation³ d0`; `d0` and `rotation d0`
are pinned to the two triangles bordering `vv'` (sizes 3, matching `htri1`/`hda_size3` below), so
`dσ` (size `≥20`) must be one of the remaining two slots `rotation² d0` / `rotation³ d0` — this is
the base fact this section starts with, proved the same way as every other 'locate the big-face
dart by elimination in a degree-`m` `Finset`' argument in this file, generalized here to degree 4
via the new `rotation_iterate_distinct_lt` helper (the existing `rotation_iterate_distinct3` only
gives 3-way distinctness, not enough for a 4-element elimination). -/
theorem rotation_iterate_distinct_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) (m : ℕ) (hdeg : Nat.card (G.neighborSet d.fst) = m) :
    ∀ i j, i < m → j < m → i ≠ j → rotation^[i] d ≠ rotation^[j] d := by
  intro i j hi hj hij heq
  have hmod : i ≡ j [MOD Nat.card (G.neighborSet d.fst)] :=
    (rotation_iterate_eq_iterate_iff_modEq rotation hrot d i j).mp heq
  rw [hdeg] at hmod
  have hmod' : i % m = j % m := hmod
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod'
  exact hij hmod'

/-- Iterating `rotation` as many times as the degree of a dart's source returns the dart. -/
theorem rotation_iterate_deg {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    rotation^[Nat.card (G.neighborSet d.fst)] d = d := by
  have hmod : Nat.card (G.neighborSet d.fst) ≡ 0 [MOD Nat.card (G.neighborSet d.fst)] :=
    (Nat.modEq_zero_iff_dvd).mpr dvd_rfl
  have h := (rotation_iterate_eq_iterate_iff_modEq rotation hrot d _ 0).mpr hmod
  simpa using h


/-! ### The sigma-local engine (ralph 93) -/

theorem exists_iterate_eq_of_sameCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 d : G.Dart)
    (h : (faceSuccessor rotation).SameCycle d0 d) :
    ∃ k < faceSize rotation d0, (faceSuccessor rotation)^[k] d0 = d := by
  obtain ⟨S, hSeq, hScard⟩ := faceSuccessor_orbit_isCycleOn rotation d0
  have hcyc : (faceSuccessor rotation).IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d0
  have hd0mem : d0 ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  have hdmem : d ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact h
  obtain ⟨k, hk, hkeq⟩ := hcyc.exists_pow_eq hd0mem hdmem
  refine ⟨k, by rwa [hScard] at hk, ?_⟩
  rw [Equiv.Perm.coe_pow] at hkeq
  exact hkeq

/-! ### Arithmetic helpers -/

/-- A smaller face has a larger reciprocal (copied from `work/scratch-lemma2.4-induction.lean`). -/
private theorem one_div_le_inv_of_le (a m : ℕ) (ha : 0 < a) (h : a ≤ m) :
    (1 : ℚ) / (m : ℚ) ≤ (a : ℚ)⁻¹ := by
  have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hm' : (0 : ℚ) < (m : ℚ) := by
    have h0 : 0 < m := lt_of_lt_of_le ha h
    exact_mod_cast h0
  rw [one_div, inv_le_comm₀ hm' (inv_pos.mpr ha'), inv_inv]
  exact_mod_cast h

private theorem card_triple (x y z : ℕ) : (({x, y, z} : Multiset ℕ)).card = 3 := by simp

private theorem card_quad (x y z t : ℕ) : (({x, y, z, t} : Multiset ℕ)).card = 4 := by simp

private theorem card_quint (x y z t u : ℕ) : (({x, y, z, t, u} : Multiset ℕ)).card = 5 := by simp

private theorem inv_sum_triple (x y z : ℕ) :
    ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private theorem inv_sum_quad (x y z t : ℕ) :
    ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private theorem inv_sum_quint (x y z t u : ℕ) :
    ((({x, y, z, t, u} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

/-- The curvature expression on a literal three-face vector. -/
private theorem curv_triple_val (x y z : ℕ) :
    (1 : ℚ) - ((({x, y, z} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [inv_sum_triple, card_triple]
  push_cast
  ring

private theorem curv_quad_val (x y z t : ℕ) :
    (1 : ℚ) - ((({x, y, z, t} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [inv_sum_quad, card_quad]
  push_cast
  ring

private theorem curv_quint_val (x y z t u : ℕ) :
    (1 : ℚ) - ((({x, y, z, t, u} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t, u} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ - 3 / 2 := by
  rw [inv_sum_quint, card_quint]
  push_cast
  ring
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The darts out of `v` are counted by `v`'s degree (classical-instance form, matching
`work/dev-curvature.lean`). -/
private theorem darts_card_eq_deg (v : Fin n) :
    (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v

/-- **The face across an edge, seen from the near endpoint.**  `rotation g` and `g.symm` lie on
the same face, so the slot `rotation g` of `g.fst` carries the size of the face on the other
side of the edge of `g`.  (Paper: the two faces of `F^(e)(e)` are `{face g, face g.symm}`.) -/
private theorem faceSize_rotation_eq_symm (r : Equiv.Perm G.Dart) (g : G.Dart) :
    faceSize r (r g) = faceSize r g.symm := by
  refine (faceSize_eq_of_sameCycle r g.symm (r g) ⟨1, ?_⟩).symm
  simp only [zpow_one]
  exact congrArg (⇑r) (SimpleGraph.Dart.symm_symm g)

/-- **The star of a degree-three vertex, read off one of its darts.**  The face vector of
`g.fst` is `{|face g|, |face (rotation g)|, |face (rotation^2 g)|}`.  This is the bridge between
the *face vector* that every spec extraction speaks about and the *rotation slots* that the
sigma-local arguments of sections 6/7/9 speak about. -/
private theorem star_deg_three (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 3) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r (r g), faceSize r (r (r g))} := by
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 3 hdeg
  have hne01 : g ≠ r g := by
    have := hdist 0 1 (by omega) (by omega) (by omega); rw [e1] at this; exact this
  have hne02 : g ≠ r (r g) := by
    have := hdist 0 2 (by omega) (by omega) (by omega); rw [e2] at this; exact this
  have hne12 : r g ≠ r (r g) := by
    have := hdist 1 2 (by omega) (by omega) (by omega); rw [e1, e2] at this; exact this
  have hnm1 : g ∉ ({r g, r (r g)} : Finset G.Dart) := by simp [hne01, hne02]
  have hnm2 : r g ∉ ({r (r g)} : Finset G.Dart) := by simp [hne12]
  have hcard : ({g, r g, r (r g)} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
      Finset.card_singleton]
  have hsub : ({g, r g, r (r g)} : Finset G.Dart)
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact rotation_preserves_fst r hrot g
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot g]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ ({g, r g, r (r g)} : Finset G.Dart).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : ({g, r g, r (r g)} : Finset G.Dart)
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : ({g, r g, r (r g)} : Finset G.Dart).val = {g, r g, r (r g)} := by
    rw [Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2,
      Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl

/-- **The corner identity.**  If the dart `g` of a face lies at a degree-three vertex and `p` is
the previous dart of that face (`faceSuccessor p = g`), then the face vector of `g.fst` is
`{|face g|, |face g.symm|, |face p.symm|}`: the face itself, and the two faces on the other
sides of the two boundary edges of the face at that vertex. -/
private theorem corner_vector_deg3 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 3) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r p.symm} := by
  have hprev : r (r g) = p.symm := by
    have h3 : r (r (r g)) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h3
  rw [star_deg_three r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]


/-- **The star of a degree-four vertex, read off one of its darts.** -/
private theorem star_deg_four (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r (g), faceSize r (r g), faceSize r (r (r g)), faceSize r (r (r (r g)))} := by
  have e0 : (⇑r)^[0] g = g := rfl
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have e3 : (⇑r)^[3] g = r (r (r g)) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 4 hdeg
  have hne01 : (g) ≠ (r g) := by
    have h := hdist 0 1 (by omega) (by omega) (by omega)
    rw [e0, e1] at h; exact h
  have hne02 : (g) ≠ (r (r g)) := by
    have h := hdist 0 2 (by omega) (by omega) (by omega)
    rw [e0, e2] at h; exact h
  have hne03 : (g) ≠ (r (r (r g))) := by
    have h := hdist 0 3 (by omega) (by omega) (by omega)
    rw [e0, e3] at h; exact h
  have hne12 : (r g) ≠ (r (r g)) := by
    have h := hdist 1 2 (by omega) (by omega) (by omega)
    rw [e1, e2] at h; exact h
  have hne13 : (r g) ≠ (r (r (r g))) := by
    have h := hdist 1 3 (by omega) (by omega) (by omega)
    rw [e1, e3] at h; exact h
  have hne23 : (r (r g)) ≠ (r (r (r g))) := by
    have h := hdist 2 3 (by omega) (by omega) (by omega)
    rw [e2, e3] at h; exact h
  have hnm0 : (g) ∉ ({r g, r (r g), r (r (r g))} : Finset G.Dart) := by
    simp [hne01, hne02, hne03]
  have hnm1 : (r g) ∉ ({r (r g), r (r (r g))} : Finset G.Dart) := by
    simp [hne12, hne13]
  have hnm2 : (r (r g)) ∉ ({r (r (r g))} : Finset G.Dart) := by
    simp [hne23]
  have hcard : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).card = 4 := by
    rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2, Finset.card_singleton]
  have hsub : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart))
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rw [rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart))
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).val = {g, r g, r (r g), r (r (r g))} := by
    rw [Finset.insert_val_of_notMem hnm0, Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2, Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl

/-- **The star of a degree-five vertex, read off one of its darts.** -/
private theorem star_deg_five (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r (g), faceSize r (r g), faceSize r (r (r g)), faceSize r (r (r (r g))), faceSize r (r (r (r (r g))))} := by
  have e0 : (⇑r)^[0] g = g := rfl
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have e3 : (⇑r)^[3] g = r (r (r g)) := rfl
  have e4 : (⇑r)^[4] g = r (r (r (r g))) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 5 hdeg
  have hne01 : (g) ≠ (r g) := by
    have h := hdist 0 1 (by omega) (by omega) (by omega)
    rw [e0, e1] at h; exact h
  have hne02 : (g) ≠ (r (r g)) := by
    have h := hdist 0 2 (by omega) (by omega) (by omega)
    rw [e0, e2] at h; exact h
  have hne03 : (g) ≠ (r (r (r g))) := by
    have h := hdist 0 3 (by omega) (by omega) (by omega)
    rw [e0, e3] at h; exact h
  have hne04 : (g) ≠ (r (r (r (r g)))) := by
    have h := hdist 0 4 (by omega) (by omega) (by omega)
    rw [e0, e4] at h; exact h
  have hne12 : (r g) ≠ (r (r g)) := by
    have h := hdist 1 2 (by omega) (by omega) (by omega)
    rw [e1, e2] at h; exact h
  have hne13 : (r g) ≠ (r (r (r g))) := by
    have h := hdist 1 3 (by omega) (by omega) (by omega)
    rw [e1, e3] at h; exact h
  have hne14 : (r g) ≠ (r (r (r (r g)))) := by
    have h := hdist 1 4 (by omega) (by omega) (by omega)
    rw [e1, e4] at h; exact h
  have hne23 : (r (r g)) ≠ (r (r (r g))) := by
    have h := hdist 2 3 (by omega) (by omega) (by omega)
    rw [e2, e3] at h; exact h
  have hne24 : (r (r g)) ≠ (r (r (r (r g)))) := by
    have h := hdist 2 4 (by omega) (by omega) (by omega)
    rw [e2, e4] at h; exact h
  have hne34 : (r (r (r g))) ≠ (r (r (r (r g)))) := by
    have h := hdist 3 4 (by omega) (by omega) (by omega)
    rw [e3, e4] at h; exact h
  have hnm0 : (g) ∉ ({r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne01, hne02, hne03, hne04]
  have hnm1 : (r g) ∉ ({r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne12, hne13, hne14]
  have hnm2 : (r (r g)) ∉ ({r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne23, hne24]
  have hnm3 : (r (r (r g))) ∉ ({r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne34]
  have hcard : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).card = 5 := by
    rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2, Finset.card_insert_of_notMem hnm3, Finset.card_singleton]
  have hsub : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart))
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r (r g))), rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart))
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).val = {g, r g, r (r g), r (r (r g)), r (r (r (r g)))} := by
    rw [Finset.insert_val_of_notMem hnm0, Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2, Finset.insert_val_of_notMem hnm3, Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl

/-- The previous boundary dart of the face, as the last rotation slot (degree four). -/
private theorem corner_vector_deg4 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r (r (r g)), faceSize r p.symm} := by
  have hprev : r (r (r g)) = p.symm := by
    have h4 : r (r (r (r g))) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h4
  rw [star_deg_four r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]

/-- The previous boundary dart of the face, as the last rotation slot (degree five). -/
private theorem corner_vector_deg5 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r (r (r g)), faceSize r (r (r (r g))),
          faceSize r p.symm} := by
  have hprev : r (r (r (r g))) = p.symm := by
    have h5 : r (r (r (r (r g)))) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h5
  rw [star_deg_five r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]

/-- **The face vector of a boundary vertex of a face, in all three admissible degrees.**  `g` is
the boundary dart of the face at the vertex and `p` the previous one; the face vector always
begins with the face itself and the face across the edge of `g`, and ends with the face across
the edge of `p`.  Degrees outside `[3,5]` are excluded by `degree_le_five` (which `main` gets
from `0 < curvature`) and by the hypothesis `3 <= deg`. -/
private theorem corner_cases (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hlo : 3 ≤ Nat.card (G.neighborSet g.fst)) (hhi : Nat.card (G.neighborSet g.fst) ≤ 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {faceSize r g, faceSize r g.symm, faceSize r p.symm}
      ∨ (∃ x : ℕ, Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {faceSize r g, faceSize r g.symm, x, faceSize r p.symm})
      ∨ (∃ x y : ℕ, Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {faceSize r g, faceSize r g.symm, x, y, faceSize r p.symm}) := by
  interval_cases hdeg : Nat.card (G.neighborSet g.fst)
  · exact Or.inl (corner_vector_deg3 r hrot p g hpg hdeg)
  · exact Or.inr (Or.inl ⟨_, corner_vector_deg4 r hrot p g hpg hdeg⟩)
  · exact Or.inr (Or.inr ⟨_, _, corner_vector_deg5 r hrot p g hpg hdeg⟩)

/-! #### Walking around a face -/

/-- Every dart of a face has the same face size. -/
private theorem faceSize_iterate (r : Equiv.Perm G.Dart) (d : G.Dart) (i : ℕ) :
    faceSize r ((faceSuccessor r)^[i] d) = faceSize r d :=
  (faceSize_eq_of_sameCycle r d _ (sameCycle_iterate r d i)).symm

/-- A face of size five closes up after five steps. -/
private theorem faceSuccessor_five (r : Equiv.Perm G.Dart) (d : G.Dart)
    (h5 : faceSize r d = 5) : (faceSuccessor r)^[5] d = d := by
  rw [← h5]; exact dσ_returns_after_faceSize r d

/-- A face of size seven closes up after seven steps. -/
private theorem faceSuccessor_seven (r : Equiv.Perm G.Dart) (d : G.Dart)
    (h7 : faceSize r d = 7) : (faceSuccessor r)^[7] d = d := by
  rw [← h7]; exact dσ_returns_after_faceSize r d

/-- **The corner identity along a face, in index form.**  With
`s j := |face ((faceSuccessor^[j] d).symm)|` the size of the face on the other side of the `j`-th
boundary edge of the face through `d`, a degree-three vertex `v_(i+1)` of that face has face
vector `{|sigma|, s (i+1), s i}`. -/
private theorem corner_vector_index (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) (i : ℕ)
    (hdeg : Nat.card (G.neighborSet ((faceSuccessor r)^[i + 1] d).fst) = 3) :
    Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[i + 1] d).fst)).val
      = {faceSize r d, faceSize r (((faceSuccessor r)^[i + 1] d).symm),
          faceSize r (((faceSuccessor r)^[i] d).symm)} := by
  have hstep : faceSuccessor r ((faceSuccessor r)^[i] d) = (faceSuccessor r)^[i + 1] d :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [corner_vector_deg3 r hrot _ _ hstep hdeg, faceSize_iterate r d (i + 1)]

/-! #### The parity engine

Along a face, write `b i` for the Boolean 'the face on the other side of the `i`-th boundary edge
is one of the sizes we are counting'.  A boundary vertex belongs to the counting set `A u B` of
sections 6/7/9 exactly when `b` *changes* between its two edges; the number of changes around a
cycle is even, which is the paper's `2L = A + B`.  For the extreme cases the sharp form is: on a
face of odd size the Boolean cannot change at every vertex. -/

/-- A Boolean sequence that changes at every step takes the value `b 0` exactly at even indices. -/
private theorem alt_parity (b : ℕ → Bool) (halt : ∀ i, b (i + 1) = !b i) :
    ∀ i, b (2 * i) = b 0 ∧ b (2 * i + 1) = !b 0 := by
  intro i
  induction i with
  | zero => exact ⟨rfl, halt 0⟩
  | succ k ih =>
      have h1 : b (2 * k + 1) = !b 0 := ih.2
      have h2 : b (2 * k + 2) = b 0 := by
        have := halt (2 * k + 1)
        rw [h1] at this
        simpa using this
      have h3 : b (2 * k + 3) = !b 0 := by
        have := halt (2 * k + 2)
        rw [h2] at this
        exact this
      refine ⟨?_, ?_⟩
      · have : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [this]; exact h2
      · have : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [this]; exact h3

/-- **Odd cycles admit no alternation.**  If a Boolean sequence changes at every step and is
periodic with an odd period, it is contradictory.  This is the parity fact behind the paper's
'`A + B = 2L` is even, hence `A + B < |sigma|`' for faces of odd size. -/
private theorem alt_odd (b : ℕ → Bool) (k : ℕ) (hper : b k = b 0)
    (halt : ∀ i, b (i + 1) = !b i) (hodd : k % 2 = 1) : False := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have := (alt_parity b halt m).2
  rw [← hm, hper] at this
  exact (Bool.not_ne_self (b 0)) this.symm

/-! ### `K(v)` from the face vector -/

/-- The instance bridge of NOTES.md: inside `curvature` the `Fintype G.Dart` instance comes from
the `classical` tactic, so the sum prints identically but is a different atom. -/
private theorem curvature_eq (r : Equiv.Perm G.Dart) (v : Fin n) :
    curvature r v = 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ := by
  unfold curvature; congr 1

/-- **The curvature layer.**  `K(v) = 1 - |f(v)|/2 + Sum_{j in f(v)} 1/j` (paper section 1.1). -/
private theorem curvature_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    curvature r v = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
  classical
  have hcard : m.card = Nat.card (G.neighborSet v) := by
    rw [← hm, Multiset.card_map, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      = (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
    rw [← hm, Multiset.map_map]
    rfl
  rw [curvature_eq, hsum, hcard]

/-- `K(v)` at a three-face vertex. -/
private theorem curv_triple (r : Equiv.Perm G.Dart) (v : Fin n) (x y z : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [curvature_vector r v _ hm, curv_triple_val]

/-- `K(v)` at a four-face vertex. -/
private theorem curv_quad (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [curvature_vector r v _ hm, curv_quad_val]

/-- `K(v)` at a five-face vertex. -/
private theorem curv_quint (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t u : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t, u}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ - 3 / 2 := by
  rw [curvature_vector r v _ hm, curv_quint_val]

/-! ### Section 6 base (ralph 94): the pentagon presentation

The five boundary vertices of a pentagon are pairwise distinct, the set of vertices the face
visits is exactly the set of sources of its five boundary darts, and a `finsum` over all vertices
of a function vanishing off that set collapses to a five-term sum over `Finset.range 5`.  Plus the
two local curvature facts that the counting argument of section 6 rests on: a boundary vertex with
a face of size `>= 14` across one of its two `sigma`-edges has degree three and a face of size
`<= 4` across the other one.
-/

/-- From `m <= a` (with `m > 0`): `1/a <= 1/m` (copied from
`work/scratch-lemma2.4-induction.lean`). -/
private theorem inv_le_one_div_of_le (a m : ℕ) (hm : 0 < m) (h : m ≤ a) :
    (a : ℚ)⁻¹ ≤ 1 / (m : ℚ) := by
  have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have ha' : (0 : ℚ) < (a : ℚ) := by
    have h0 : 0 < a := lt_of_lt_of_le hm h
    exact_mod_cast h0
  rw [one_div, inv_le_comm₀ ha' (inv_pos.mpr hm'), inv_inv]
  exact_mod_cast h

/-- Every entry of a face vector is a face size, hence at least three.  Needed because
`corner_vector_deg4` / `_deg5` present the unknown middle slots as bare naturals. -/
private theorem mem_face_vector_ge_three (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (x : ℕ) (hx : x ∈ m) : 3 ≤ x := by
  rw [← hm] at hx
  obtain ⟨d, _, hd⟩ := Multiset.mem_map.1 hx
  rw [← hd]; exact hf d

/-- At most five faces meet at a vertex of positive curvature (the classical-instance form of
`degree_le_five`). -/
private theorem deg_le_five (r : Equiv.Perm G.Dart) (v : Fin n)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hk : 0 < curvature r v) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  have hbound : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (faceSize r d : ℚ)⁻¹ ≤ (1 : ℚ) / 3 := by
    intro d _
    exact inv_le_one_div_of_le (faceSize r d) 3 (by norm_num) (hf d)
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      ≤ (Nat.card (G.neighborSet v) : ℚ) * ((1 : ℚ) / 3) := by
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (1 : ℚ) / 3 :=
          Finset.sum_le_sum hbound
      _ = ((Finset.univ.filter (fun d : G.Dart => d.fst = v)).card : ℚ) * ((1 : ℚ) / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card (G.neighborSet v) : ℚ) * ((1 : ℚ) / 3) := by rw [darts_card_eq_deg]
  rw [curvature_eq] at hk
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
  by_contra hc
  have hc6 : 6 ≤ Nat.card (G.neighborSet v) := by omega
  have h6 : (6 : ℚ) ≤ (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hc6
  linarith

/-! #### Walking a pentagon without revisiting a vertex -/

/-- `rotation` fixes no dart: a fixed dart would be the only dart at its source vertex. -/
private theorem rotation_ne_self (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (e : G.Dart) : r e ≠ e := by
  intro h
  have h3 := hdeg3 e.fst
  have hd := rotation_iterate_distinct_lt r hrot e (Nat.card (G.neighborSet e.fst)) rfl 0 1
    (by omega) (by omega) (by omega)
  refine hd ?_
  simp only [Function.iterate_zero_apply, Function.iterate_one]
  exact h.symm

/-- Walking one step along a face moves to a different vertex. -/
private theorem face_step_one_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (e : G.Dart) :
    (faceSuccessor r e).fst ≠ e.fst := by
  rw [faceSuccessor_fst_eq_snd r hrot]
  exact e.adj.ne'

/-- Walking two steps along a face moves to a different vertex: returning after two steps would
make the second boundary dart equal to `e.symm`, i.e. would make `rotation` fix a dart. -/
private theorem face_step_two_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (e : G.Dart) :
    ((faceSuccessor r)^[2] e).fst ≠ e.fst := by
  intro h
  have h2 : (faceSuccessor r)^[2] e = faceSuccessor r (faceSuccessor r e) := rfl
  have hfst : (faceSuccessor r e).fst = e.snd := faceSuccessor_fst_eq_snd r hrot e
  have hsnd : (faceSuccessor r e).snd = e.fst := by
    rw [h2, faceSuccessor_fst_eq_snd r hrot] at h
    exact h
  have hx : faceSuccessor r e = e.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst hsnd
  have hfix : r e.symm = e.symm := hx
  exact rotation_ne_self r hrot hdeg3 e.symm hfix

/-- A pentagon's boundary walk does not return to its starting vertex before closing up. -/
private theorem pent_step_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5)
    (t : ℕ) (ht : 0 < t) (ht5 : t < 5) :
    ((faceSuccessor r)^[t] d).fst ≠ d.fst := by
  have hclose : (faceSuccessor r)^[5] d = d := faceSuccessor_five r d h5
  interval_cases t
  · simpa using face_step_one_ne r hrot d
  · exact face_step_two_ne r hrot hdeg3 d
  · intro hcontra
    refine face_step_two_ne r hrot hdeg3 ((faceSuccessor r)^[3] d) ?_
    have hback : (faceSuccessor r)^[2] ((faceSuccessor r)^[3] d) = d := by
      rw [← Function.iterate_add_apply]
      simpa using hclose
    rw [hback]
    exact hcontra.symm
  · intro hcontra
    refine face_step_one_ne r hrot ((faceSuccessor r)^[4] d) ?_
    have hback : faceSuccessor r ((faceSuccessor r)^[4] d) = d := by
      have hs : (faceSuccessor r)^[4 + 1] d = faceSuccessor r ((faceSuccessor r)^[4] d) :=
        Function.iterate_succ_apply' (faceSuccessor r) 4 d
      rw [← hs]
      simpa using hclose
    rw [hback]
    exact hcontra.symm

/-- **The five boundary vertices of a pentagon are pairwise distinct.**  Unlike
`lemma_2_4_case2_boundary_vertices_distinct` (which needs `|sigma| >= 20` and Table 2.1), this is
pure walk combinatorics: a closed sub-walk would have length one or two on one of the two arcs,
and neither is possible. -/
private theorem pent_vertices_distinct (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5) :
    ∀ i j, i < 5 → j < 5 → i ≠ j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
  have key : ∀ i j, i < 5 → j < 5 → i < j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
    intro i j _ hj hij
    have hbase : faceSize r ((faceSuccessor r)^[i] d) = 5 := by
      rw [faceSize_iterate]; exact h5
    have hstep : (faceSuccessor r)^[j - i] ((faceSuccessor r)^[i] d)
        = (faceSuccessor r)^[j] d := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have hne := pent_step_ne r hrot hdeg3 ((faceSuccessor r)^[i] d) hbase (j - i)
      (by omega) (by omega)
    rw [hstep] at hne
    exact fun h => hne h.symm
  intro i j hi hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hi hj h
  · exact fun hh => key j i hj hi h hh.symm

/-! #### The incidence set of a face -/

/-- **The vertices a face visits are exactly the sources of its boundary darts.**  The forward
direction is the only place in this project that needs to undo a `Quot.mk` equality; it goes
through `Quot.eqvGen_exact` and `SameCycle.equivalence`. -/
private theorem face_incident_iff (r : Equiv.Perm G.Dart) (d : G.Dart) (v : Fin n) :
    (∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d)
      ↔ ∃ i, i < faceSize r d ∧ ((faceSuccessor r)^[i] d).fst = v := by
  constructor
  · rintro ⟨e, hev, hq⟩
    have hsc : (faceSuccessor r).SameCycle d e :=
      ((Equiv.Perm.SameCycle.equivalence (faceSuccessor r)).eqvGen_iff).1
        (Quot.eqvGen_exact hq.symm)
    obtain ⟨k, hk, hke⟩ := exists_iterate_eq_of_sameCycle r d e hsc
    exact ⟨k, hk, by rw [hke]; exact hev⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨(faceSuccessor r)^[i] d, hi, (Quot.sound (sameCycle_iterate r d i)).symm⟩

/-- **Localisation of the charge sum over a pentagon.**  A function vanishing at every vertex the
face does not visit has `finsum` equal to the five-term sum along the boundary walk.  The
conclusion does not mention `d`, so it may be re-derived from any boundary dart of the same face --
this is what lets the four cases of section 6 be stated with the base point rotated. -/
private theorem pent_sum_localise (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5)
    (F : Fin n → ℚ)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0) :
    (∑ᶠ v, F v) = ∑ i ∈ Finset.range 5, F ((faceSuccessor r)^[i] d).fst := by
  classical
  have hinj : ∀ x ∈ Finset.range 5, ∀ y ∈ Finset.range 5,
      ((faceSuccessor r)^[x] d).fst = ((faceSuccessor r)^[y] d).fst → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact pent_vertices_distinct r hrot hdeg3 d h5 x y (Finset.mem_range.1 hx)
      (Finset.mem_range.1 hy) hne hxy
  have himg : ∑ v ∈ (Finset.range 5).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
      = ∑ i ∈ Finset.range 5, F ((faceSuccessor r)^[i] d).fst := Finset.sum_image hinj
  rw [finsum_eq_sum_of_fintype, ← himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  refine hz x ?_
  rintro ⟨e, hev, hq⟩
  obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d x).1 ⟨e, hev, hq⟩
  rw [h5] at hi
  exact hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hiv⟩)

/-! #### The local curvature facts of section 6 -/

/-- **A big face across one `sigma`-edge forces a degree-three corner with a small face across the
other one.**  If the face on the far side of the boundary edge of `g` has size `>= 14`, then the
vertex `g.fst` of the pentagon has degree three, so its face vector is `{5, |face g.symm|,
|face p.symm|}`, and the third face has size at most four.  This is the 'converse needs
admissibility' step of `archive/prop-3.4-lean-probe.md` section 15, discharged from
`0 < curvature` alone. -/
private theorem pent_corner_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r g.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {5, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r p.symm ≤ 4 := by
  classical
  have hb : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 14 :=
    inv_le_one_div_of_le _ 14 (by norm_num) hbig
  have ha3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  have ha : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h5] at h3
    refine ⟨h3, ?_⟩
    by_contra hge
    have hge5 : (5 : ℕ) ≤ faceSize r p.symm := by omega
    have ha5 : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
      inv_le_one_div_of_le _ 5 (by norm_num) hge5
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h5] at h4
    rw [curv_quad r g.fst 5 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h5] at h5'
    rw [curv_quint r g.fst 5 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith

/-- **No two big faces at one corner of a pentagon**, the local fact behind the paper's
`2L = A + B`: a boundary vertex is an endpoint of at most one `sigma`-edge whose far face has
size `>= 14`. -/
private theorem pent_no_two_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r g.symm) (hbig' : 14 ≤ faceSize r p.symm) : False := by
  have := (pent_corner_big r hrot hf hpos hdeg3 p g hpg h5 hbig).2
  omega

/-- Rotating a three-element multiset literal, so that a corner's face vector can be matched
against the rows of `H5`, which list the small entries first. -/
private theorem triple_rotate (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {z, x, y} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- **The type of a corner with one big edge.**  A boundary vertex of the pentagon whose far face
across the edge of `g` has size `>= 14` has face vector `{3, 5, b}` or `{4, 5, b}` with
`b = |face g.symm|`, and in the second case `b <= 19`.  These are exactly the paper`s sets `B` and
`A` of section 6 -- except that a `{3, 5, b}` corner with `b >= 20` is *not* excluded here (the
paper excludes it by Table 2.1, which `main` does not have); such a corner gets `phi = 0` from the
support row of `H5`, so it contributes nothing, which is all the counting argument needs. -/
private theorem pent_corner_type (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r g.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 5, faceSize r g.symm}
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
          = {4, 5, faceSize r g.symm} ∧ faceSize r g.symm ≤ 19) := by
  obtain ⟨hvec, hle4⟩ := pent_corner_big r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  interval_cases hp : (faceSize r p.symm)
  · exact Or.inl (by rw [hvec, triple_rotate])
  · refine Or.inr ⟨by rw [hvec, triple_rotate], ?_⟩
    by_contra hge
    have hge20 : (20 : ℕ) ≤ faceSize r g.symm := by omega
    have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 20 :=
      inv_le_one_div_of_le _ 20 (by norm_num) hge20
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 (faceSize r g.symm) 4 hvec] at hK
    norm_num at hK
    linarith

/-! #### Section 6, layer 1: the per-vertex charge bounds

`H5`'s clause 2 and the curvature layer together bound the charge
`c(v) = (K(v) - 2/209) * phi(v, sigma)` of every boundary vertex.  The rows that section 6's
counting argument uses (`archive/section-6-count-design.md` section 3) are: `c(v) >= -21/4000`
always (the paper's `c1 = -0.00525`, attained to within 5e-5 at `(4,5,19)`), `c(v) >= 0` off the
paper's set `A = {f(v) = (4,5,b), 14 <= b <= 19}`, the `B`-row `c(v) >= 479/12540` on `(3,5,b)`
with `14 <= b <= 19`, the row `c(v) >= 943/108680` for `4 in f(v)` off `A` (the paper's `c2`,
minimum at `(4,5,13)`) and the exact `(3,4,4,5)` value `149/6270`.  The value `phi(v, sigma)` is
abstracted as a rational `q` together with the `H5` clauses that constrain it, so that `main` can
feed the clauses in directly. -/

/-- The three casts that the curvature evaluators leave behind on the entries `3`, `4`, `5`. -/
private theorem inv_three_cast : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num

private theorem inv_four_cast : ((4 : ℕ) : ℚ)⁻¹ = 1 / 4 := by norm_num

private theorem inv_five_cast : ((5 : ℕ) : ℚ)⁻¹ = 1 / 5 := by norm_num

/-- Distinguishing two face vectors by an entry one of them lacks. -/
private theorem ne_of_mem_not_mem (m m' : Multiset ℕ) (k : ℕ) (hk : k ∉ m) (hk' : k ∈ m') :
    m ≠ m' := by
  intro h
  rw [h] at hk
  exact hk hk'

/-- A three-face vector is never a four-face vector. -/
private theorem triple_ne_quad (x y z p q s t : ℕ) : ({x, y, z} : Multiset ℕ) ≠ {p, q, s, t} := by
  intro h
  have hc := congrArg Multiset.card h
  rw [card_triple, card_quad] at hc
  omega

/-- The number of faces at a vertex is its degree (the card half of `curvature_vector`). -/
private theorem face_vector_card (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    m.card = Nat.card (G.neighborSet v) := by
  classical
  rw [← hm, Multiset.card_map, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v

/-- Two distinct entries of a multiset can be pulled off its front. -/
private theorem two_mem_split (m : Multiset ℕ) (a b : ℕ) (hab : a ≠ b) (ha : a ∈ m) (hb : b ∈ m) :
    ∃ m', m = a ::ₘ b ::ₘ m' := by
  obtain ⟨m1, hm1⟩ := Multiset.exists_cons_of_mem ha
  have hb1 : b ∈ m1 := by
    rw [hm1] at hb
    rcases Multiset.mem_cons.1 hb with h | h
    · exact absurd h.symm hab
    · exact h
  obtain ⟨m2, hm2⟩ := Multiset.exists_cons_of_mem hb1
  exact ⟨m2, by rw [hm1, hm2]⟩

/-- **The vertices a pentagon's counting argument can see.**  A vertex of positive curvature with
both a square and a pentagon among its faces has face vector `{4, 5, b}` with `b <= 19`,
`{3, 3, 4, 5}` or `{3, 4, 4, 5}`.  This is the completeness enumeration of
`archive/section-6-count-design.md` section 3, proved from `0 < curvature` alone (no Table 2.1):
degree five is impossible, degree four forces an entry `3` and then a second entry `<= 4`. -/
private theorem pent_vertex_classify (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h4 : 4 ∈ m) (h5 : 5 ∈ m) :
    (∃ b, 3 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}) ∨ m = {3, 3, 4, 5} ∨ m = {3, 4, 4, 5} := by
  classical
  obtain ⟨m', hm'⟩ := two_mem_split m 4 5 (by norm_num) h4 h5
  have hcard : m.card = Nat.card (G.neighborSet v) := face_vector_card r v m hm
  have hlo : 3 ≤ m.card := by rw [hcard]; exact hdeg3 v
  have hhi : m.card ≤ 5 := by rw [hcard]; exact deg_le_five r v hf (hpos v)
  have hc' : m.card = m'.card + 2 := by
    rw [hm', Multiset.card_cons, Multiset.card_cons]
  have hlo' : 1 ≤ m'.card := by omega
  have hhi' : m'.card ≤ 3 := by omega
  have hK := hpos v
  interval_cases hcm : (Multiset.card m')
  · obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, b} := by rw [hm, hm', hb]; simp only [Multiset.insert_eq_cons]
    refine Or.inl ⟨b, ?_, ?_, by rw [hm', hb]; simp only [Multiset.insert_eq_cons]⟩
    · exact mem_face_vector_ge_three r hf v m hm b (by rw [hm', hb]; simp)
    · by_contra hge
      have hb20 : 20 ≤ b := by omega
      have hbq : ((b : ℕ) : ℚ)⁻¹ ≤ 1 / 20 := inv_le_one_div_of_le _ 20 (by norm_num) hb20
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast] at hK
      norm_num at hbq
      linarith
  · obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, x, y} := by rw [hm, hm', hxy]; simp only [Multiset.insert_eq_cons]
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf v m hm x (by rw [hm', hxy]; simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf v m hm y (by rw [hm', hxy]; simp)
    rw [curv_quad r v 4 5 x y hmv, inv_four_cast, inv_five_cast] at hK
    have hthree : x = 3 ∨ y = 3 := by
      by_contra hc
      have hcx : x ≠ 3 := fun h => hc (Or.inl h)
      have hcy : y ≠ 3 := fun h => hc (Or.inr h)
      have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hx4
      have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hy4
      norm_num at hxq hyq
      linarith
    rcases hthree with hx | hy
    · subst hx
      rw [inv_three_cast] at hK
      have hy4 : y ≤ 4 := by
        by_contra hge
        have hy5 : 5 ≤ y := by omega
        have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := inv_le_one_div_of_le _ 5 (by norm_num) hy5
        norm_num at hyq
        linarith
      interval_cases y
      · exact Or.inr (Or.inl (by rw [hm', hxy]; decide))
      · exact Or.inr (Or.inr (by rw [hm', hxy]; decide))
    · subst hy
      rw [inv_three_cast] at hK
      have hx4 : x ≤ 4 := by
        by_contra hge
        have hx5 : 5 ≤ x := by omega
        have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := inv_le_one_div_of_le _ 5 (by norm_num) hx5
        norm_num at hxq
        linarith
      interval_cases x
      · exact Or.inr (Or.inl (by rw [hm', hxy]; decide))
      · exact Or.inr (Or.inr (by rw [hm', hxy]; decide))
  · exfalso
    obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, x, y, z} := by rw [hm, hm', hxyz]; simp only [Multiset.insert_eq_cons]
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf v m hm x (by rw [hm', hxyz]; simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf v m hm y (by rw [hm', hxyz]; simp)
    have hz3 : 3 ≤ z := mem_face_vector_ge_three r hf v m hm z (by rw [hm', hxyz]; simp)
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hzq : ((z : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hz3
    rw [curv_quint r v 4 5 x y z hmv, inv_four_cast, inv_five_cast] at hK
    norm_num at hxq hyq hzq
    linarith

/-- **Every boundary vertex outside the paper's set `A` has non-negative charge.**  Either
`phi(v, sigma) = 0`, or the support row of `H5` leaves only face vectors with
`K(v) > 2/209`: `(3,5,a)` with `14 <= a <= 19`, `(4,5,b)` with `b <= 13`, `(3,3,4,5)` and
`(3,4,4,5)`. -/
private theorem sec6_c_nonneg (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h5 : 5 ∈ m) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → q = 0)
    (hnotA : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}) :
    0 ≤ (curvature r v - 2 / 209) * q := by
  classical
  rcases eq_or_ne q 0 with hq | hq
  · rw [hq, mul_zero]
  refine mul_nonneg ?_ hq0
  by_cases h4 : 4 ∈ m
  · rcases pent_vertex_classify r hf hpos hdeg3 v m hm h4 h5 with
      ⟨b, hb3, hb19, hbm⟩ | h335 | h3445
    · have hb13 : b ≤ 13 := by
        by_contra hc
        exact hnotA ⟨b, by omega, hb19, hbm⟩
      have hbq : (1 : ℚ) / 13 ≤ ((b : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le b 13 (by omega) hb13
      have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {4, 5, b} := by rw [hm, hbm]
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast]
      norm_num at hbq
      linarith
    · have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 3, 4, 5} := by rw [hm, h335]
      rw [curv_quad r v 3 3 4 5 hmv]
      norm_num
    · have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 4, 4, 5} := by rw [hm, h3445]
      rw [curv_quad r v 3 4 4 5 hmv]
      norm_num
  · by_cases hB : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}
    · obtain ⟨a, ha14, ha19, ham⟩ := hB
      have haq : (1 : ℚ) / 19 ≤ ((a : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le a 19 (by omega) ha19
      have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 5, a} := by rw [hm, ham]
      rw [curv_triple r v 3 5 a hmv, inv_three_cast, inv_five_cast]
      norm_num at haq
      linarith
    · exact absurd (hsupp h4 hB) hq

/-- **The universal lower bound `c1 = -0.00525` of section 6.**  Off `A` the charge is
non-negative; on `A` the three rows of `H5` with `cv < 0` give it exactly, the worst being
`(4,5,19)` at `-87/16720 = -0.0052033`. -/
private theorem sec6_c_lower (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h5 : 5 ∈ m) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → q = 0)
    (h1718 : m = {4, 5, 17} ∨ m = {4, 5, 18} → q = 1)
    (h19 : m = {4, 5, 19} → q = 3 / 4) :
    -(21 / 4000 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  by_cases hA : ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}
  · obtain ⟨b, hb14, hb19, hbm⟩ := hA
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, b} := by rw [hm, hbm]
    have hKv : curvature r v = 1 / 4 + 1 / 5 + ((b : ℕ) : ℚ)⁻¹ - 1 / 2 := by
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast]
    interval_cases b
    · rw [hKv]; push_cast; linarith
    · rw [hKv]; push_cast; linarith
    · rw [hKv]; push_cast; linarith
    · rw [hKv, h1718 (Or.inl hbm)]; norm_num
    · rw [hKv, h1718 (Or.inr hbm)]; norm_num
    · rw [hKv, h19 hbm]; norm_num
  · have := sec6_c_nonneg r hf hpos hdeg3 v m hm h5 q hq0 hsupp hA
    linarith

/-- **The `B`-row of section 6**: a `(3,5,b)` corner with `14 <= b <= 19` has charge at least
`479/12540 = 0.0381978` (the paper's `0.0382`, which is a rounding up of this value). -/
private theorem sec6_c_B (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (b : ℕ) (hb14 : 14 ≤ b) (hb19 : b ≤ 19) (hbm : m = {3, 5, b})
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q) :
    (479 / 12540 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  have h4m : (4 : ℕ) ∉ m := by
    rw [hbm]
    intro hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    omega
  have hq2 : (1 : ℚ) / 2 ≤ q :=
    hhalf (ne_of_mem_not_mem m _ 4 h4m (by decide)) (ne_of_mem_not_mem m _ 4 h4m (by decide))
      (ne_of_mem_not_mem m _ 4 h4m (by decide)) (by rw [hbm]; exact triple_ne_quad 3 5 b 3 4 4 5)
      (Or.inr ⟨b, hb14, hb19, hbm⟩)
  have hbq : (1 : ℚ) / 19 ≤ ((b : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le b 19 (by omega) hb19
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 5, b} := by rw [hm, hbm]
  have hKv : curvature r v = 1 / 3 + 1 / 5 + ((b : ℕ) : ℚ)⁻¹ - 1 / 2 := by
    rw [curv_triple r v 3 5 b hmv, inv_three_cast, inv_five_cast]
  norm_num at hbq
  have hK : (479 : ℚ) / 6270 ≤ curvature r v - 2 / 209 := by rw [hKv]; linarith
  calc (479 : ℚ) / 12540 = (479 / 6270) * (1 / 2) := by norm_num
    _ ≤ (curvature r v - 2 / 209) * q :=
        mul_le_mul hK hq2 (by norm_num) (by linarith)

/-- **The row `4 in f(v)`, `v` not in `A` and `f(v) != (3,4,4,5)`** of section 6: charge at least
`943/108680 = 0.0086785` (the paper's `c2`; the minimum is at `(4,5,13)`). -/
private theorem sec6_c_four (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h4 : 4 ∈ m) (h5 : 5 ∈ m) (q : ℚ)
    (hnotA : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}) (hne : m ≠ {3, 4, 4, 5})
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q) :
    (943 / 108680 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  have hq2 : (1 : ℚ) / 2 ≤ q :=
    hhalf (fun h => hnotA ⟨17, by norm_num, by norm_num, h⟩)
      (fun h => hnotA ⟨18, by norm_num, by norm_num, h⟩)
      (fun h => hnotA ⟨19, by norm_num, by norm_num, h⟩) hne (Or.inl h4)
  have hK : (943 : ℚ) / 54340 ≤ curvature r v - 2 / 209 := by
    rcases pent_vertex_classify r hf hpos hdeg3 v m hm h4 h5 with
      ⟨b, hb3, hb19, hbm⟩ | h335 | h3445
    · have hb13 : b ≤ 13 := by
        by_contra hc
        exact hnotA ⟨b, by omega, hb19, hbm⟩
      have hbq : (1 : ℚ) / 13 ≤ ((b : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le b 13 (by omega) hb13
      have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {4, 5, b} := by rw [hm, hbm]
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast]
      norm_num at hbq
      linarith
    · have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 3, 4, 5} := by rw [hm, h335]
      rw [curv_quad r v 3 3 4 5 hmv]
      norm_num
    · exact absurd h3445 hne
  calc (943 : ℚ) / 108680 = (943 / 54340) * (1 / 2) := by norm_num
    _ ≤ (curvature r v - 2 / 209) * q :=
        mul_le_mul hK hq2 (by norm_num) (by linarith)

/-- **The non-special `(3,4,4,5)` row** of section 6 (table 5.8 / rule `R(3,4,4,5)`): charge
exactly `149/6270 = 0.0237639`.  This is the term that makes the tight case `L = 2, A = 4` of the
counting argument come out at `4 * c1 + 149/6270 = 0.00276 >= 0.002`. -/
private theorem sec6_c_3445 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hbm : m = {3, 4, 4, 5}) (hq1 : q = 1) :
    (149 / 6270 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 4, 4, 5} := by rw [hm, hbm]
  rw [curv_quad r v 3 4 4 5 hmv, hq1]
  norm_num

/-! #### Section 6, layer 2: the bridges the four-case count needs

The four cases of `archive/section-6-count-design.md` section 4 argue about the *edges* of the
pentagon, while `H5` speaks about the *face vectors* of its vertices.  These four lemmas are the
translation: a face across a boundary edge is a face at either endpoint; an `A`-corner has a
square across its other boundary edge; a large entry of a corner's face vector is the face across
one of its two boundary edges (so an `A`- or `B`-corner forces a counted edge); and a non-zero
charge sum puts positive `phi` on one of the five corners. -/

/-- The size of any face at `v` is an entry of `v`'s face vector. -/
private theorem faceSize_mem_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (e : G.Dart) (he : e.fst = v) : faceSize r e ∈ m := by
  classical
  rw [← hm]
  refine Multiset.mem_map_of_mem _ ?_
  simp [he]

/-- **The face across a boundary edge is a face at the near endpoint too.**  The slot
`rotation g` carries it (`faceSize_rotation_eq_symm`), and `rotation` fixes the source vertex. -/
private theorem pent_edge_face_mem (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : faceSize r g.symm ∈ m := by
  have h := faceSize_mem_vector r g.fst m hm (r g) (rotation_preserves_fst r hrot g)
  rwa [faceSize_rotation_eq_symm] at h

/-- **An `A`-corner has a square across its other boundary edge.**  If the corner `g.fst` has face
vector `{4, 5, |face g.symm|}` with `|face g.symm| >= 14`, then the face across the incoming edge
`p` is a square.  (The `4` of the vector cannot be the big entry, and `pent_corner_big` already
pins the vector to `{5, |face g.symm|, |face p.symm|}`.) -/
private theorem pent_corner_A_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (hbig : 14 ≤ faceSize r g.symm)
    (hA : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {4, 5, faceSize r g.symm}) : faceSize r p.symm = 4 := by
  obtain ⟨hvec, _⟩ := pent_corner_big r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h4mem : (4 : ℕ) ∈ ({5, faceSize r g.symm, faceSize r p.symm} : Multiset ℕ) := by
    rw [← hvec, hA]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
  omega

/-- **A large entry of a corner's face vector is the face across one of its two boundary edges.**
Used contrapositively: if no boundary edge of the pentagon carries a face of size `14..19`, then
no corner is of type `(3,5,a)` or `(4,5,b)` with `14 <= a, b <= 19`, i.e. the sets `A` and `B` of
section 6 are empty. -/
private theorem pent_corner_mem_edge (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) (hcard : m.card = 3) (a : ℕ) (ha : a ∈ m) (ha5 : a ≠ 5) :
    faceSize r g.symm = a ∨ faceSize r p.symm = a := by
  have hdeg : Nat.card (G.neighborSet g.fst) = 3 := by
    rw [← face_vector_card r g.fst m hm]; exact hcard
  have hvec := corner_vector_deg3 r hrot p g hpg hdeg
  rw [hm, h5] at hvec
  rw [hvec] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with h | h | h
  · exact absurd h ha5
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- **A non-zero sum puts a positive value on one of the five corners.**  (`H5`'s antecedent
`(sum_v phi v sigma) != 0` with clause (a)'s `0 <= phi`.) -/
private theorem pent_exists_pos (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0)
    (hne : (∑ᶠ v, F v) ≠ 0) :
    ∃ i, i < 5 ∧ 0 < F ((faceSuccessor r)^[i] d).fst := by
  by_contra hc
  refine hne ?_
  rw [pent_sum_localise r hrot hdeg3 d h5 F hz]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hnp : ¬ (0 < F ((faceSuccessor r)^[i] d).fst) :=
    fun h => hc ⟨i, Finset.mem_range.1 hi, h⟩
  exact le_antisymm (not_lt.1 hnp) (hnn _)

/-! #### Section 6, layer 3: the mirror corner lemmas and the two-square corner

The four cases of `archive/section-6-count-design.md` section 4 need the corner facts on *both*
boundary edges.  `pent_corner_big` / `pent_corner_type` / `pent_corner_A_prev` speak about the face
across the edge of `g`, i.e. the *outgoing* boundary edge of the corner `g.fst`; a counted edge has
two endpoints, and at the far one the counted face lies across the *incoming* edge.  The curvature
argument is symmetric in the two edges (`corner_cases` presents the vector as
`{|sigma|, |face g.symm|, |face p.symm|}` in every degree), so the mirror lemmas are the same
proofs with the roles of the two exchanged.

The last two lemmas supply the tight case `L = 2, A = 4` of the count: there the odd corner has a
square across *both* its boundary edges, which forces `(4,4,5)` or `(3,4,4,5)` and hence a charge
of at least `149/6270`.  `pent_corner_notA` is the contrapositive of `pent_corner_mem_edge`, used
whenever a corner's two boundary edges are both uncounted. -/

/-- Swapping the first two entries of a three-element multiset literal. -/
private theorem triple_swap (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {y, x, z} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- **Mirror of `pent_corner_big`.**  A face of size `>= 14` across the *incoming* boundary edge
forces a degree-three corner whose *outgoing* edge carries a face of size at most four. -/
private theorem pent_corner_big_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {5, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r g.symm ≤ 4 := by
  classical
  have hb : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 14 :=
    inv_le_one_div_of_le _ 14 (by norm_num) hbig
  have ha3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  have ha : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h5] at h3
    refine ⟨h3, ?_⟩
    by_contra hge
    have hge5 : (5 : ℕ) ≤ faceSize r g.symm := by omega
    have ha5 : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
      inv_le_one_div_of_le _ 5 (by norm_num) hge5
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h5] at h4
    rw [curv_quad r g.fst 5 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h5] at h5'
    rw [curv_quint r g.fst 5 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith

/-- **Mirror of `pent_corner_type`.**  A corner whose incoming boundary edge carries a face of
size `>= 14` is of type `(3,5,b)` or `(4,5,b)` with `b` that size, and in the second case
`b <= 19`. -/
private theorem pent_corner_type_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 5, faceSize r p.symm}
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
          = {4, 5, faceSize r p.symm} ∧ faceSize r p.symm ≤ 19) := by
  obtain ⟨hvec, hle4⟩ := pent_corner_big_prev r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  interval_cases hq : (faceSize r g.symm)
  · exact Or.inl (by rw [hvec, triple_swap])
  · refine Or.inr ⟨by rw [hvec, triple_swap], ?_⟩
    by_contra hge
    have hge20 : (20 : ℕ) ≤ faceSize r p.symm := by omega
    have hbq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 20 :=
      inv_le_one_div_of_le _ 20 (by norm_num) hge20
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 4 (faceSize r p.symm) hvec] at hK
    norm_num at hK
    linarith

/-- **Mirror of `pent_corner_A_prev`.**  An `A`-corner whose counted face lies across its incoming
edge has a square across its outgoing edge. -/
private theorem pent_corner_A_next (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (hbig : 14 ≤ faceSize r p.symm)
    (hA : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {4, 5, faceSize r p.symm}) : faceSize r g.symm = 4 := by
  obtain ⟨hvec, _⟩ := pent_corner_big_prev r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h4mem : (4 : ℕ) ∈ ({5, faceSize r g.symm, faceSize r p.symm} : Multiset ℕ) := by
    rw [← hvec, hA]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
  omega

/-- **A corner with a square across both of its boundary edges** has face vector `(4,4,5)` or
`(3,4,4,5)`: degree three gives `(4,4,5)`; degree four forces the fourth face to be a triangle
(`-3/10 + 1/x > 0`); degree five is impossible (`-4/5 + 2/3 < 0`).  This is the odd corner `v4` of
the tight case `L = 2` of the count, whose two neighbours on `sigma` are `A`-corners. -/
private theorem pent_corner_two_squares (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hout : faceSize r g.symm = 4) (hin : faceSize r p.symm = 4) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m) :
    m = {4, 4, 5} ∨ m = {3, 4, 4, 5} := by
  classical
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h5, hout, hin] at h3
    have hmm : m = ({5, 4, 4} : Multiset ℕ) := by rw [← hm]; exact h3
    exact Or.inl (by rw [hmm]; decide)
  · rw [h5, hout, hin] at h4
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hK := hpos g.fst
    rw [curv_quad r g.fst 5 4 x 4 h4] at hK
    have hx4 : x ≤ 3 := by
      by_contra hc
      have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) (by omega)
      norm_num at hK
      linarith
    have hxe : x = 3 := by omega
    rw [hxe] at h4
    have hmm : m = ({5, 4, 3, 4} : Multiset ℕ) := by rw [← hm]; exact h4
    exact Or.inr (by rw [hmm]; decide)
  · exfalso
    rw [h5, hout, hin] at h5'
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [curv_quint r g.fst 5 4 x y 4 h5'] at hK
    norm_num at hK
    linarith

/-- **The charge of a two-square corner** is at least `149/6270`, the `(3,4,4,5)` value: on
`(4,4,5)` the curvature is `1/5` and `H5`'s catch-all gives `phi >= 1/2`, worth `199/2090`; on
`(3,4,4,5)` the special row gives `phi = 1` and the charge is exactly `149/6270`. -/
private theorem sec6_c_two_squares (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hcase : m = {4, 4, 5} ∨ m = {3, 4, 4, 5})
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q)
    (hq1 : m = {3, 4, 4, 5} → q = 1) :
    (149 / 6270 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  rcases hcase with h445 | h3445
  · have hq2 : (1 : ℚ) / 2 ≤ q :=
      hhalf (by rw [h445]; decide) (by rw [h445]; decide) (by rw [h445]; decide)
        (by rw [h445]; exact triple_ne_quad 4 4 5 3 4 4 5) (Or.inl (by rw [h445]; decide))
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 4, 5} := by rw [hm, h445]
    have hK : (199 : ℚ) / 1045 ≤ curvature r v - 2 / 209 := by
      rw [curv_triple r v 4 4 5 hmv, inv_four_cast, inv_five_cast]
      norm_num
    calc (149 : ℚ) / 6270 ≤ (199 / 1045) * (1 / 2) := by norm_num
      _ ≤ (curvature r v - 2 / 209) * q := mul_le_mul hK hq2 (by norm_num) (by linarith)
  · exact sec6_c_3445 r v m hm q h3445 (hq1 h3445)

/-- **A corner both of whose boundary edges are uncounted is not in `A`.**  An `A`-vector
`{4,5,b}` has three entries, so `pent_corner_mem_edge` applies and puts `b` across one of the two
boundary edges. -/
private theorem pent_corner_notA (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : ¬ (14 ≤ faceSize r g.symm ∧ faceSize r g.symm ≤ 19))
    (hin : ¬ (14 ≤ faceSize r p.symm ∧ faceSize r p.symm ≤ 19)) :
    ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b} := by
  rintro ⟨b, hb14, hb19, hbm⟩
  have hcard : m.card = 3 := by rw [hbm]; rfl
  have hbmem : b ∈ m := by rw [hbm]; simp
  rcases pent_corner_mem_edge r hrot p g hpg h5 m hm hcard b hbmem (by omega) with h | h
  · exact hout ⟨by omega, by omega⟩
  · exact hin ⟨by omega, by omega⟩

/-! #### Section 6, layer 4: the counting argument

`sec6_edge0` is the heart of section 6: *one* counted boundary edge (edge `0`, between the corners
`g0.fst` and `g1.fst`) together with the emptiness of the paper's set `B` already forces the whole
estimate, by the three sub-cases of `archive/section-6-count-design.md` section 4 (`L = 1`, and
`L = 2` in its two cyclic shapes).  The lemma is stated for an explicit presentation
`g0, ..., g4` of the pentagon rather than for iterates of a base dart, so that the five rotations
of the base point needed by the top-level case analysis are five instantiations of it. -/

/-- `d.symm` starts where `d` ends. -/
private theorem dart_symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl

/-- All darts of a face have its size (one step along the boundary walk). -/
private theorem faceSize_succ_eq (r : Equiv.Perm G.Dart) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) : faceSize r g = faceSize r p := by
  refine (faceSize_eq_of_sameCycle r p g ⟨1, ?_⟩).symm
  simpa using hpg

/-- Consecutive boundary darts represent the same face. -/
private theorem quot_of_succ (r : Equiv.Perm G.Dart) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) :
    Quot.mk (faceSuccessor r).SameCycle g = Quot.mk (faceSuccessor r).SameCycle p :=
  (Quot.sound (⟨1, by simpa using hpg⟩ : (faceSuccessor r).SameCycle p g)).symm

/-- The face itself is an entry of every one of its corners' face vectors. -/
private theorem pent_five_mem (r : Equiv.Perm G.Dart) (g : G.Dart) (h5 : faceSize r g = 5)
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : 5 ∈ m := by
  have h := faceSize_mem_vector r g.fst m hm g rfl
  rwa [h5] at h

/-- **One counted edge suffices.**  Given a pentagon `g0, ..., g4` of `sigma`, no corner of type
`(3,5,a)` with `14 <= a <= 19` (the paper's `B = empty`), and a face of size `14..19` across the
boundary edge of `g0`, the five charges already add up to at least `0.002`.

Proof (the three sub-cases of `archive/section-6-count-design.md` section 4).  Both endpoints of
the counted edge are of type `(4,5,a)` with `14 <= a <= 19` -- the paper's set `A` -- because `B`
is empty (`pent_corner_type`, `pent_corner_type_prev`), and an `A`-corner has a square across its
other boundary edge (`pent_corner_A_prev`, `pent_corner_A_next`), so edges `1` and `4` are
uncounted.  If edge `2` is counted then so is the pair `{0,2}`, and the odd corner `g4.fst` has a
square across both its edges; if edge `3` is counted the same holds for `g2.fst`; the odd corner
then contributes `149/6270` against the universal `-21/4000` of the other four (this is the tight
case, `0.0027639 >= 0.002`).  Otherwise `L = 1` and the two corners `g2.fst`, `g4.fst` next to the
counted edge each have a square, giving `2 * 943/108680 - 2 * 21/4000 = 0.0068 >= 0.002`. -/
private theorem sec6_edge0 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (g0 g1 g2 g3 g4 : G.Dart)
    (hs0 : faceSuccessor r g0 = g1) (hs1 : faceSuccessor r g1 = g2)
    (hs2 : faceSuccessor r g2 = g3) (hs3 : faceSuccessor r g3 = g4)
    (hs4 : faceSuccessor r g4 = g0) (h5 : faceSize r g0 = 5)
    (hsig : Quot.mk (faceSuccessor r).SameCycle g0 = σ)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → F v = 0) ∧
      (m = {4, 5, 17} ∨ m = {4, 5, 18} → F v = 1) ∧
      (m = {4, 5, 19} → F v = 3 / 4) ∧
      (m = {3, 4, 4, 5} → F v = 0 ∨ F v = 1) ∧
      (m = {3, 4, 4, 5} → (∃ d e : G.Dart, Quot.mk (faceSuccessor r).SameCycle d = σ ∧
          (d.fst = v ∧ e.fst = d.snd ∨ d.snd = v ∧ e.fst = d.fst) ∧
          14 ≤ faceSize r e ∧ faceSize r e ≤ 19) → F v = 1) ∧
      (m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
        (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ F v))
    (hnoB : ∀ v, (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧
        Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 5, a})
    (hb0 : 14 ≤ faceSize r g0.symm) (hb0' : faceSize r g0.symm ≤ 19) :
    (0.002 : ℚ) ≤ (curvature r g0.fst - 2 / 209) * F g0.fst
      + (curvature r g1.fst - 2 / 209) * F g1.fst
      + (curvature r g2.fst - 2 / 209) * F g2.fst
      + (curvature r g3.fst - 2 / 209) * F g3.fst
      + (curvature r g4.fst - 2 / 209) * F g4.fst := by
  have hnum : (0.002 : ℚ) = 1 / 500 := by norm_num
  rw [hnum]
  -- the walk data
  have hq1 : Quot.mk (faceSuccessor r).SameCycle g1 = σ := by
    rw [← hsig]; exact quot_of_succ r g0 g1 hs0
  have hq2 : Quot.mk (faceSuccessor r).SameCycle g2 = σ := by
    rw [← hq1]; exact quot_of_succ r g1 g2 hs1
  have hq3 : Quot.mk (faceSuccessor r).SameCycle g3 = σ := by
    rw [← hq2]; exact quot_of_succ r g2 g3 hs2
  have hq4 : Quot.mk (faceSuccessor r).SameCycle g4 = σ := by
    rw [← hq3]; exact quot_of_succ r g3 g4 hs3
  have h51 : faceSize r g1 = 5 := by rw [faceSize_succ_eq r g0 g1 hs0]; exact h5
  have h52 : faceSize r g2 = 5 := by rw [faceSize_succ_eq r g1 g2 hs1]; exact h51
  have h53 : faceSize r g3 = 5 := by rw [faceSize_succ_eq r g2 g3 hs2]; exact h52
  have h54 : faceSize r g4 = 5 := by rw [faceSize_succ_eq r g3 g4 hs3]; exact h53
  obtain ⟨hsupp0, h1718_0, h19_0, -, -, hhalf0⟩ := hspec g0.fst _ rfl ⟨g0, rfl, hsig⟩
  obtain ⟨hsupp1, h1718_1, h19_1, -, -, hhalf1⟩ := hspec g1.fst _ rfl ⟨g1, rfl, hq1⟩
  obtain ⟨hsupp2, h1718_2, h19_2, -, hsp2, hhalf2⟩ := hspec g2.fst _ rfl ⟨g2, rfl, hq2⟩
  obtain ⟨hsupp3, h1718_3, h19_3, -, -, hhalf3⟩ := hspec g3.fst _ rfl ⟨g3, rfl, hq3⟩
  obtain ⟨hsupp4, h1718_4, h19_4, -, hsp4, hhalf4⟩ := hspec g4.fst _ rfl ⟨g4, rfl, hq4⟩
  -- the universal lower bound on every corner
  have hlow0 : -(21 / 4000 : ℚ) ≤ (curvature r g0.fst - 2 / 209) * F g0.fst :=
    sec6_c_lower r hf hpos hdeg3 g0.fst _ rfl (pent_five_mem r g0 h5 _ rfl) _ (hnn _)
      hsupp0 h1718_0 h19_0
  have hlow1 : -(21 / 4000 : ℚ) ≤ (curvature r g1.fst - 2 / 209) * F g1.fst :=
    sec6_c_lower r hf hpos hdeg3 g1.fst _ rfl (pent_five_mem r g1 h51 _ rfl) _ (hnn _)
      hsupp1 h1718_1 h19_1
  have hlow2 : -(21 / 4000 : ℚ) ≤ (curvature r g2.fst - 2 / 209) * F g2.fst :=
    sec6_c_lower r hf hpos hdeg3 g2.fst _ rfl (pent_five_mem r g2 h52 _ rfl) _ (hnn _)
      hsupp2 h1718_2 h19_2
  have hlow3 : -(21 / 4000 : ℚ) ≤ (curvature r g3.fst - 2 / 209) * F g3.fst :=
    sec6_c_lower r hf hpos hdeg3 g3.fst _ rfl (pent_five_mem r g3 h53 _ rfl) _ (hnn _)
      hsupp3 h1718_3 h19_3
  have hlow4 : -(21 / 4000 : ℚ) ≤ (curvature r g4.fst - 2 / 209) * F g4.fst :=
    sec6_c_lower r hf hpos hdeg3 g4.fst _ rfl (pent_five_mem r g4 h54 _ rfl) _ (hnn _)
      hsupp4 h1718_4 h19_4
  -- both endpoints of the counted edge lie in `A`, so edges 1 and 4 are uncounted
  have hA0 : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g0.fst)).val
      = {4, 5, faceSize r g0.symm} := by
    rcases pent_corner_type r hrot hf hpos hdeg3 g4 g0 hs4 h5 hb0 with hB | ⟨hA, -⟩
    · exact absurd ⟨_, hb0, hb0', hB⟩ (hnoB g0.fst ⟨g0, rfl, hsig⟩)
    · exact hA
  have hsq4 : faceSize r g4.symm = 4 :=
    pent_corner_A_prev r hrot hf hpos hdeg3 g4 g0 hs4 h5 hb0 hA0
  have hA1 : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g1.fst)).val
      = {4, 5, faceSize r g0.symm} := by
    rcases pent_corner_type_prev r hrot hf hpos hdeg3 g0 g1 hs0 h51 hb0 with hB | ⟨hA, -⟩
    · exact absurd ⟨_, hb0, hb0', hB⟩ (hnoB g1.fst ⟨g1, rfl, hq1⟩)
    · exact hA
  have hsq1 : faceSize r g1.symm = 4 :=
    pent_corner_A_next r hrot hf hpos hdeg3 g0 g1 hs0 h51 hb0 hA1
  by_cases hce2 : 14 ≤ faceSize r g2.symm ∧ faceSize r g2.symm ≤ 19
  · -- the pair of counted edges is `{0, 2}`; the odd corner is `g4.fst`
    have hA3 : Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g3.fst)).val
        = {4, 5, faceSize r g2.symm} := by
      rcases pent_corner_type_prev r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce2.1 with hB | ⟨hA, -⟩
      · exact absurd ⟨_, hce2.1, hce2.2, hB⟩ (hnoB g3.fst ⟨g3, rfl, hq3⟩)
      · exact hA
    have hsq3 : faceSize r g3.symm = 4 :=
      pent_corner_A_next r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce2.1 hA3
    have hcase4 := pent_corner_two_squares r hrot hf hpos hdeg3 g3 g4 hs3 h54 hsq4 hsq3 _ rfl
    have hbig4 : (149 / 6270 : ℚ) ≤ (curvature r g4.fst - 2 / 209) * F g4.fst := by
      refine sec6_c_two_squares r g4.fst _ rfl _ hcase4 hhalf4 (fun hq => hsp4 hq ?_)
      refine ⟨g4, r g0, hq4, Or.inl ⟨rfl, ?_⟩, ?_, ?_⟩
      · rw [rotation_preserves_fst r hrot g0, ← faceSuccessor_fst_eq_snd r hrot g4, hs4]
      · rw [faceSize_rotation_eq_symm]; exact hb0
      · rw [faceSize_rotation_eq_symm]; exact hb0'
    linarith
  by_cases hce3 : 14 ≤ faceSize r g3.symm ∧ faceSize r g3.symm ≤ 19
  · -- the pair of counted edges is `{0, 3}`; the odd corner is `g2.fst`
    have hA3 : Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g3.fst)).val
        = {4, 5, faceSize r g3.symm} := by
      rcases pent_corner_type r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce3.1 with hB | ⟨hA, -⟩
      · exact absurd ⟨_, hce3.1, hce3.2, hB⟩ (hnoB g3.fst ⟨g3, rfl, hq3⟩)
      · exact hA
    have hsq2 : faceSize r g2.symm = 4 :=
      pent_corner_A_prev r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce3.1 hA3
    have hcase2 := pent_corner_two_squares r hrot hf hpos hdeg3 g1 g2 hs1 h52 hsq2 hsq1 _ rfl
    have hbig2 : (149 / 6270 : ℚ) ≤ (curvature r g2.fst - 2 / 209) * F g2.fst := by
      refine sec6_c_two_squares r g2.fst _ rfl _ hcase2 hhalf2 (fun hq => hsp2 hq ?_)
      refine ⟨g1, g0.symm, hq1, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← faceSuccessor_fst_eq_snd r hrot g1, hs1]
      · rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot g0, hs0]
      · exact hb0
      · exact hb0'
    linarith
  · -- `L = 1`: the corners `g2.fst` and `g4.fst` each have a square, `g3.fst` is off `A`
    have hnotA3 : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g3.fst)).val = {4, 5, b} :=
      pent_corner_notA r hrot g2 g3 hs2 h53 _ rfl hce3 hce2
    have hzero3 : (0 : ℚ) ≤ (curvature r g3.fst - 2 / 209) * F g3.fst :=
      sec6_c_nonneg r hf hpos hdeg3 g3.fst _ rfl (pent_five_mem r g3 h53 _ rfl) _ (hnn _)
        hsupp3 hnotA3
    have hnotA2 : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val = {4, 5, b} :=
      pent_corner_notA r hrot g1 g2 hs1 h52 _ rfl hce2 (by rw [hsq1]; omega)
    have hnotA4 : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g4.fst)).val = {4, 5, b} :=
      pent_corner_notA r hrot g3 g4 hs3 h54 _ rfl (by rw [hsq4]; omega) hce3
    have h4mem2 : (4 : ℕ) ∈ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val := by
      have h := faceSize_mem_vector r g2.fst _ rfl g1.symm
        (by rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot g1, hs1])
      rwa [hsq1] at h
    have h4mem4 : (4 : ℕ) ∈ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g4.fst)).val := by
      have h := pent_edge_face_mem r hrot g4 _ rfl
      rwa [hsq4] at h
    have hc2 : (943 / 108680 : ℚ) ≤ (curvature r g2.fst - 2 / 209) * F g2.fst := by
      by_cases h3445 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val = ({3, 4, 4, 5} : Multiset ℕ)
      · have hval : F g2.fst = 1 := by
          refine hsp2 h3445 ⟨g1, g0.symm, hq1, Or.inr ⟨?_, ?_⟩, hb0, hb0'⟩
          · rw [← faceSuccessor_fst_eq_snd r hrot g1, hs1]
          · rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot g0, hs0]
        have h := sec6_c_3445 r g2.fst _ rfl _ h3445 hval
        linarith
      · exact sec6_c_four r hf hpos hdeg3 g2.fst _ rfl h4mem2 (pent_five_mem r g2 h52 _ rfl) _
          hnotA2 h3445 hhalf2
    have hc4 : (943 / 108680 : ℚ) ≤ (curvature r g4.fst - 2 / 209) * F g4.fst := by
      by_cases h3445 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g4.fst)).val = ({3, 4, 4, 5} : Multiset ℕ)
      · have hval : F g4.fst = 1 := by
          refine hsp4 h3445 ⟨g4, r g0, hq4, Or.inl ⟨rfl, ?_⟩, ?_, ?_⟩
          · rw [rotation_preserves_fst r hrot g0, ← faceSuccessor_fst_eq_snd r hrot g4, hs4]
          · rw [faceSize_rotation_eq_symm]; exact hb0
          · rw [faceSize_rotation_eq_symm]; exact hb0'
        have h := sec6_c_3445 r g4.fst _ rfl _ h3445 hval
        linarith
      · exact sec6_c_four r hf hpos hdeg3 g4.fst _ rfl h4mem4 (pent_five_mem r g4 h54 _ rfl) _
          hnotA4 h3445 hhalf4
    linarith

/-- **A corner with positive charge and no counted edge** contributes at least `943/108680`: it is
off `A` (`pent_corner_notA`), the support row forces `4` into its face vector unless it is a
`B`-corner, and on `(3,4,4,5)` the two-valued row gives `phi = 1`.  This is the distinguished
corner of the case `L = 0` of the count. -/
private theorem sec6_corner_pos (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hout : ¬ (14 ≤ faceSize r g.symm ∧ faceSize r g.symm ≤ 19))
    (hin : ¬ (14 ≤ faceSize r p.symm ∧ faceSize r p.symm ≤ 19)) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (q : ℚ) (hqpos : 0 < q) (hnoB : ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a})
    (hsupp : 4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → q = 0)
    (hor : m = {3, 4, 4, 5} → q = 0 ∨ q = 1)
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q) :
    (943 / 108680 : ℚ) ≤ (curvature r g.fst - 2 / 209) * q := by
  have hnotA := pent_corner_notA r hrot p g hpg h5 m hm hout hin
  by_cases h3445 : m = ({3, 4, 4, 5} : Multiset ℕ)
  · have hq1 : q = 1 := by
      rcases hor h3445 with h | h
      · rw [h] at hqpos; exact absurd hqpos (lt_irrefl 0)
      · exact h
    have h := sec6_c_3445 r g.fst m hm q h3445 hq1
    linarith
  · have h4 : (4 : ℕ) ∈ m := by
      by_contra h4n
      rw [hsupp h4n hnoB] at hqpos
      exact absurd hqpos (lt_irrefl 0)
    exact sec6_c_four r hf hpos hdeg3 g.fst m hm h4 (pent_five_mem r g h5 m hm) q hnotA h3445 hhalf

/-- **Section 6 of the paper (face size five), the whole estimate.**  This is exactly what `main`
must prove for the class `|sigma| = 5` -- `H5` of `work/dev-prop34-spec.lean` -- with `phi`'s
clauses taken as the hypothesis `hspec` and `sigma` presented by one of its boundary darts.

The case analysis of `archive/section-6-count-design.md` section 4: if some corner is of type
`(3,5,a)` with `14 <= a <= 19` (the paper's set `B`) that corner alone contributes `479/12540`
against the universal `-21/4000` of the other four; otherwise, if any boundary edge carries a face
of size `14..19`, `sec6_edge0` applies to the presentation rotated to that edge; otherwise no
corner is in `A`, every charge is non-negative, and the corner carrying positive `phi` (which
exists because the charge sum is non-zero) contributes `943/108680`. -/
private theorem sec6_count (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (d : G.Dart)
    (hd : Quot.mk (faceSuccessor r).SameCycle d = σ) (h5 : faceSize r d = 5)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) → F v = 0)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → F v = 0) ∧
      (m = {4, 5, 17} ∨ m = {4, 5, 18} → F v = 1) ∧
      (m = {4, 5, 19} → F v = 3 / 4) ∧
      (m = {3, 4, 4, 5} → F v = 0 ∨ F v = 1) ∧
      (m = {3, 4, 4, 5} → (∃ d e : G.Dart, Quot.mk (faceSuccessor r).SameCycle d = σ ∧
          (d.fst = v ∧ e.fst = d.snd ∨ d.snd = v ∧ e.fst = d.fst) ∧
          14 ≤ faceSize r e ∧ faceSize r e ≤ 19) → F v = 1) ∧
      (m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
        (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ F v))
    (hne : (∑ᶠ v, F v) ≠ 0) :
    (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * F v := by
  have hnum : (0.002 : ℚ) = 1 / 500 := by norm_num
  rw [hnum]
  -- the vanishing hypothesis in the form `pent_sum_localise` wants it
  have hzF : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) → F v = 0 := by
    intro v hv
    refine hz v ?_
    rintro ⟨e, hev, heq⟩
    exact hv ⟨e, hev, by rw [heq, hd]⟩
  have hz' : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      (curvature r v - 2 / 209) * F v = 0 := by
    intro v hv
    rw [hzF v hv, mul_zero]
  have hloc : (∑ᶠ v, (curvature r v - 2 / 209) * F v)
      = ∑ i ∈ Finset.range 5, (curvature r ((faceSuccessor r)^[i] d).fst - 2 / 209)
          * F ((faceSuccessor r)^[i] d).fst :=
    pent_sum_localise r hrot hdeg3 d h5 (fun v => (curvature r v - 2 / 209) * F v) hz'
  rw [hloc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  -- the presentation of the pentagon by the five iterates of `d`
  have hs0 : faceSuccessor r ((faceSuccessor r)^[0] d) = (faceSuccessor r)^[1] d := rfl
  have hs1 : faceSuccessor r ((faceSuccessor r)^[1] d) = (faceSuccessor r)^[2] d := rfl
  have hs2 : faceSuccessor r ((faceSuccessor r)^[2] d) = (faceSuccessor r)^[3] d := rfl
  have hs3 : faceSuccessor r ((faceSuccessor r)^[3] d) = (faceSuccessor r)^[4] d := rfl
  have hs4 : faceSuccessor r ((faceSuccessor r)^[4] d) = (faceSuccessor r)^[0] d :=
    faceSuccessor_five r d h5
  have h50 : faceSize r ((faceSuccessor r)^[0] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h51 : faceSize r ((faceSuccessor r)^[1] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h52 : faceSize r ((faceSuccessor r)^[2] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h53 : faceSize r ((faceSuccessor r)^[3] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h54 : faceSize r ((faceSuccessor r)^[4] d) = 5 := by rw [faceSize_iterate]; exact h5
  have hq0 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[0] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 0)).symm.trans hd
  have hq1 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[1] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 1)).symm.trans hd
  have hq2 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[2] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 2)).symm.trans hd
  have hq3 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[3] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 3)).symm.trans hd
  have hq4 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[4] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 4)).symm.trans hd
  obtain ⟨hsupp0, h1718_0, h19_0, hor0, -, hhalf0⟩ :=
    hspec ((faceSuccessor r)^[0] d).fst _ rfl ⟨(faceSuccessor r)^[0] d, rfl, hq0⟩
  obtain ⟨hsupp1, h1718_1, h19_1, hor1, -, hhalf1⟩ :=
    hspec ((faceSuccessor r)^[1] d).fst _ rfl ⟨(faceSuccessor r)^[1] d, rfl, hq1⟩
  obtain ⟨hsupp2, h1718_2, h19_2, hor2, -, hhalf2⟩ :=
    hspec ((faceSuccessor r)^[2] d).fst _ rfl ⟨(faceSuccessor r)^[2] d, rfl, hq2⟩
  obtain ⟨hsupp3, h1718_3, h19_3, hor3, -, hhalf3⟩ :=
    hspec ((faceSuccessor r)^[3] d).fst _ rfl ⟨(faceSuccessor r)^[3] d, rfl, hq3⟩
  obtain ⟨hsupp4, h1718_4, h19_4, hor4, -, hhalf4⟩ :=
    hspec ((faceSuccessor r)^[4] d).fst _ rfl ⟨(faceSuccessor r)^[4] d, rfl, hq4⟩
  have hlow0 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
    (pent_five_mem r _ h50 _ rfl) _ (hnn _) hsupp0 h1718_0 h19_0
  have hlow1 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
    (pent_five_mem r _ h51 _ rfl) _ (hnn _) hsupp1 h1718_1 h19_1
  have hlow2 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
    (pent_five_mem r _ h52 _ rfl) _ (hnn _) hsupp2 h1718_2 h19_2
  have hlow3 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
    (pent_five_mem r _ h53 _ rfl) _ (hnn _) hsupp3 h1718_3 h19_3
  have hlow4 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
    (pent_five_mem r _ h54 _ rfl) _ (hnn _) hsupp4 h1718_4 h19_4
  -- first case: some corner lies in the paper's set `B`
  by_cases hB0 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[0] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB0
    have h := sec6_c_B r ((faceSuccessor r)^[0] d).fst _ rfl _ a ha14 ha19 ham hhalf0
    linarith
  by_cases hB1 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[1] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB1
    have h := sec6_c_B r ((faceSuccessor r)^[1] d).fst _ rfl _ a ha14 ha19 ham hhalf1
    linarith
  by_cases hB2 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[2] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB2
    have h := sec6_c_B r ((faceSuccessor r)^[2] d).fst _ rfl _ a ha14 ha19 ham hhalf2
    linarith
  by_cases hB3 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[3] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB3
    have h := sec6_c_B r ((faceSuccessor r)^[3] d).fst _ rfl _ a ha14 ha19 ham hhalf3
    linarith
  by_cases hB4 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[4] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB4
    have h := sec6_c_B r ((faceSuccessor r)^[4] d).fst _ rfl _ a ha14 ha19 ham hhalf4
    linarith
  -- `B` is empty: every vertex of `sigma` is one of the five corners
  have hnoB : ∀ v, (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧
        Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 5, a} := by
    rintro v ⟨e, hev, heq⟩
    obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d v).1 ⟨e, hev, by rw [heq, hd]⟩
    rw [h5] at hi
    interval_cases i
    · rw [← hiv]; exact hB0
    · rw [← hiv]; exact hB1
    · rw [← hiv]; exact hB2
    · rw [← hiv]; exact hB3
    · rw [← hiv]; exact hB4
  -- second case: some boundary edge is counted; rotate the presentation to it
  by_cases hc0 : 14 ≤ faceSize r ((faceSuccessor r)^[0] d).symm ∧
      faceSize r ((faceSuccessor r)^[0] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs0 hs1 hs2 hs3 hs4 h50 hq0 F hnn
      hspec hnoB hc0.1 hc0.2
    linarith
  by_cases hc1 : 14 ≤ faceSize r ((faceSuccessor r)^[1] d).symm ∧
      faceSize r ((faceSuccessor r)^[1] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs1 hs2 hs3 hs4 hs0 h51 hq1 F hnn
      hspec hnoB hc1.1 hc1.2
    linarith
  by_cases hc2 : 14 ≤ faceSize r ((faceSuccessor r)^[2] d).symm ∧
      faceSize r ((faceSuccessor r)^[2] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs2 hs3 hs4 hs0 hs1 h52 hq2 F hnn
      hspec hnoB hc2.1 hc2.2
    linarith
  by_cases hc3 : 14 ≤ faceSize r ((faceSuccessor r)^[3] d).symm ∧
      faceSize r ((faceSuccessor r)^[3] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs3 hs4 hs0 hs1 hs2 h53 hq3 F hnn
      hspec hnoB hc3.1 hc3.2
    linarith
  by_cases hc4 : 14 ≤ faceSize r ((faceSuccessor r)^[4] d).symm ∧
      faceSize r ((faceSuccessor r)^[4] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs4 hs0 hs1 hs2 hs3 h54 hq4 F hnn
      hspec hnoB hc4.1 hc4.2
    linarith
  -- third case `L = 0`: no counted edge at all, so no corner is in `A`
  · have hnn0 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
      (pent_five_mem r _ h50 _ rfl) _ (hnn _) hsupp0
      (pent_corner_notA r hrot _ _ hs4 h50 _ rfl hc0 hc4)
    have hnn1 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
      (pent_five_mem r _ h51 _ rfl) _ (hnn _) hsupp1
      (pent_corner_notA r hrot _ _ hs0 h51 _ rfl hc1 hc0)
    have hnn2 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
      (pent_five_mem r _ h52 _ rfl) _ (hnn _) hsupp2
      (pent_corner_notA r hrot _ _ hs1 h52 _ rfl hc2 hc1)
    have hnn3 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
      (pent_five_mem r _ h53 _ rfl) _ (hnn _) hsupp3
      (pent_corner_notA r hrot _ _ hs2 h53 _ rfl hc3 hc2)
    have hnn4 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
      (pent_five_mem r _ h54 _ rfl) _ (hnn _) hsupp4
      (pent_corner_notA r hrot _ _ hs3 h54 _ rfl hc4 hc3)
    obtain ⟨i, hi, hposF⟩ := pent_exists_pos r hrot hdeg3 d h5 F hnn hzF hne
    interval_cases i
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs4 h50 hc0 hc4 _ rfl _ hposF hB0
        hsupp0 hor0 hhalf0
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs0 h51 hc1 hc0 _ rfl _ hposF hB1
        hsupp1 hor1 hhalf1
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs1 h52 hc2 hc1 _ rfl _ hposF hB2
        hsupp2 hor2 hhalf2
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs2 h53 hc3 hc2 _ rfl _ hposF hB3
        hsupp3 hor3 hhalf3
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs3 h54 hc4 hc3 _ rfl _ hposF hB4
        hsupp4 hor4 hhalf4
      linarith

/-- `faceSize` is constant along a face, in the form the target's `Quot.lift` needs. -/
private theorem faceSize_const (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- **Section 6 of the paper (lines 1210-1211, table 6.1), the charge bound for a pentagon**,
= Proposition 3.4 (i) = `def H3` of `reductions/opg-...R2.H3.R2.H1.R3.H3.R1.lean`
(`work/real-r3-h3-r1.lean`), restated against the locally copied definitions.

The counting argument itself is `sec6_count`; all that is left here is to present `sigma` by one of
its boundary darts and to read the non-negativity of the pairing off table 6.1, whose support row
and catch-all row are complementary: a corner with no `4` in its face vector and not of type
`(3,5,a)`, `14 <= a <= 19`, has `phi = 0`, and every other corner is either one of the three exact
rows (`1`, `3/4`, or `0` or `1`) or bounded below by `1/2`. -/
private theorem sec6_r3_target :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
    ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
    (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
    ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
      (σ : Quot (faceSuccessor r).SameCycle),
      Quot.lift (faceSize r) (faceSize_const r) σ = 5 →
      (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
      (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        φ v (Sum.inl σ) = 0) →
      (∀ v (m : Multiset ℕ),
        Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
        (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        (4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → φ v (Sum.inl σ) = 0) ∧
        (m = {4, 5, 17} ∨ m = {4, 5, 18} → φ v (Sum.inl σ) = 1) ∧
        (m = {4, 5, 19} → φ v (Sum.inl σ) = 3 / 4) ∧
        (m = {3, 4, 4, 5} → φ v (Sum.inl σ) = 0 ∨ φ v (Sum.inl σ) = 1) ∧
        (m = {3, 4, 4, 5} → (∃ d e : G.Dart, Quot.mk (faceSuccessor r).SameCycle d = σ ∧
          (d.fst = v ∧ e.fst = d.snd ∨ d.snd = v ∧ e.fst = d.fst) ∧
          14 ≤ faceSize r e ∧ faceSize r e ≤ 19) → φ v (Sum.inl σ) = 1) ∧
        (m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
          (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ φ v (Sum.inl σ))) →
      (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) := by
  classical
  intro n G hG r hrot hf hpos φ σ hsize hne hzero htab
  have hdeg3 := hG.2.1
  obtain ⟨d0, rfl⟩ := Quot.exists_rep σ
  have h5 : faceSize r d0 = 5 := hsize
  -- the pairing is non-negative on the pentagon: the support row and the catch-all row of
  -- table 6.1 are complementary, and the three exact rows are all non-negative
  have hnn : ∀ v, 0 ≤ φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    intro v
    by_cases hinc : ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0
    · obtain ⟨hsupp, h1718, h19, hor, -, hhalf⟩ := htab v _ rfl hinc
      by_cases e17 : Multiset.map (faceSize r)
          (Finset.univ.filter fun d : G.Dart => d.fst = v).val = {4, 5, 17}
      · rw [h1718 (Or.inl e17)]; norm_num
      by_cases e18 : Multiset.map (faceSize r)
          (Finset.univ.filter fun d : G.Dart => d.fst = v).val = {4, 5, 18}
      · rw [h1718 (Or.inr e18)]; norm_num
      by_cases e19 : Multiset.map (faceSize r)
          (Finset.univ.filter fun d : G.Dart => d.fst = v).val = {4, 5, 19}
      · rw [h19 e19]; norm_num
      by_cases e3445 : Multiset.map (faceSize r)
          (Finset.univ.filter fun d : G.Dart => d.fst = v).val = {3, 4, 4, 5}
      · rcases hor e3445 with h | h <;> rw [h] <;> norm_num
      by_cases hsup : 4 ∈ Multiset.map (faceSize r)
            (Finset.univ.filter fun d : G.Dart => d.fst = v).val ∨
          ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
            (Finset.univ.filter fun d : G.Dart => d.fst = v).val = {3, 5, a}
      · linarith [hhalf e17 e18 e19 e3445 hsup]
      · obtain ⟨hn4, hnb⟩ := not_or.1 hsup
        rw [hsupp hn4 hnb]
    · rw [hzero v hinc]
  exact sec6_count r hrot hf hpos hdeg3 _ d0 rfl h5
    (fun v => φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0))) hnn hzero htab hne

end OMA.Sec6R3

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H3_R1.H3 :=
  OMA.Sec6R3.sec6_r3_target
