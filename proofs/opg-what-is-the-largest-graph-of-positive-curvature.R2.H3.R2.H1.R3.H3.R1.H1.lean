import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H3_R1

/-! Proof of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R3.H3.R1.H1`:
section 7 of L. Ghidelli, arXiv:1708.08502v2 (lines 1213-1352 and table 7.1), the charge bound for
a face of size 7, = Proposition 3.4 (ii).

The statement is `def H1` of the parent reduction `...R3.H3.R1`, restated here against the locally
copied toolkit: a PCC embedding with rotation system `r`, every face of size at least three, every
vertex of positive curvature, a 7-face `sigma` on which the pairing does not vanish, the clause that
only vertices incident to `sigma` contribute, and table 7.1 row by row; the conclusion is
`c(sigma) >= 0.0095`.

Notation of the proof.  `d` is a boundary dart of `sigma`, `g i = (faceSuccessor r)^[i] d`,
`v i = (g i).fst`, and `s i = faceSize r ((g i).symm)` is the face across the `i`-th boundary edge.
The two boundary edges of the corner `v i` are `g (i-1)` (incoming) and `g i` (outgoing), so at
degree three its face vector is `{7, s i, s (i-1)}`.  Call edge `i` *big* if `8 <= s i`, *counted*
if `8 <= s i <= 9` and *dead* if `10 <= s i`.

The estimate (`archive/section-7-count-design.md`).  Table 7.1 has ten rows, of which `{4,7,9}` is
the only one with negative charge; the three constants used throughout are the universal lower
bound `c1 = -295/52668 = -0.0056011` (attained there), the least charge `c7 = 153/11704 = 0.0130725`
of a corner with a `4` in its face vector (attained at `{4,7,7}`) and the least charge
`cB = 2047/52668 = 0.0388661` of a corner of type `{3,7,a}`, `a` in `{8,9}` (the paper's set `B`).
The seven boundary vertices of a 7-face are pairwise distinct, so the charge sum localises to a
seven-term sum along the boundary walk, and the case analysis is:

* some corner is a `B` row: it hands its triangle to one of its two neighbours, which is therefore
  not the negative row and so contributes at least `0`, giving `cB + 5 c1 = 0.0108606` -- the
  tightest case of the whole proof;
* otherwise, some boundary edge is counted: the two endpoints of a big edge are of type `{3,7,s}` or
  `{4,7,s}`, and with no `B` corner a counted edge has a square across the other boundary edge of
  each of its endpoints while a dead edge has a triangle there.  Anchoring the presentation at a
  counted edge, the remaining big edges are pairwise non-adjacent and leave eight patterns, in each
  of which the propagated squares either put a corner on `{4,4,7}` (charge `195/2926`) or leave two
  corners with a square each, of which at least one is not `{4,7,7}` because a corner may not see a
  7-face across both of its boundary edges.  The tightest pattern gives `0.0156452`;
* otherwise no boundary edge is counted at all, so no corner carries an `8` or a `9`: every charge
  is non-negative and the corner where the pairing is positive has a `4` in its face vector, hence
  contributes `c7 = 0.0130725`.

The whole estimate was machine-checked independently of this file by an exhaustive sweep over all
`8^7` labellings of the seven boundary edges (`work/check-sec7-full.py`): 47 623 of them are
realizable by the table and the least total is `0.0149427`, so the bound `0.0095` has 57 % of margin
outside the two cases above where the positional analysis is needed.

One deviation from the paper, in our favour: for the vector `{3,3,4,7}` the paper's table 7.1 gives
`1/4`, which makes its own case II b estimate fail by `0.0017` (see the parent reduction's audit);
this statement asks only for `1/2 <= phi` there, which is what rule `R(3,3,4,a)` of table 5.6
actually assigns, and the proof below uses exactly that.

Everything before the section-7 material is the standard toolkit of this tree: the rotation and face
walks, the corner identity (the face vector of a boundary vertex of a face is the face itself plus
the faces across its two boundary edges at that vertex), the curvature layer
(`K(v) = 1 - deg(v)/2 + sum of the reciprocals of f(v)`, paper section 1.1) and the parity engine.
-/

namespace OMA.Sec7R3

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

/-! ### Section 7 base (ralph 196): the heptagon presentation

The §7 analogue of the first block of `work/_sec6-new.lean`.  Spec:
`archive/section-7-count-design.md` (§2b for this block).

The seven boundary vertices of a 7-face are pairwise distinct, the set of vertices the face visits
is exactly the set of sources of its seven boundary darts, and a `finsum` over all vertices of a
function vanishing off that set collapses to a seven-term sum over `Finset.range 7`.

Unlike the pentagon, a 7-face admits the sub-walk length `t = 3` (and its mirror `t = 4`), which
`face_step_one_ne` / `face_step_two_ne` do not reach.  That case is closed by a curvature argument:
a vertex where the walk returns after three steps carries four pairwise distinct darts, while
`two_seven_deg_three` forces degree three at any vertex carrying two darts of face size at least
seven.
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

/-! #### Walking a heptagon without revisiting a vertex -/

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

/-- **Two boundary darts of a face are distinct when their indices are.**  Pure cycle arithmetic
(`iterate_eq_iterate_iff_modEq`), stated with the face size as a parameter so that it can be used
at `N = 7`. -/
private theorem face_dart_ne (r : Equiv.Perm G.Dart) (d : G.Dart) (N : ℕ)
    (hN : faceSize r d = N) (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    (faceSuccessor r)^[i] d ≠ (faceSuccessor r)^[j] d := by
  intro hde
  have hmod : i ≡ j [MOD faceSize r d] := (iterate_eq_iterate_iff_modEq r d i j).1 hde
  rw [hN] at hmod
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact hij hmod

/-- **Two faces of size at least seven at a vertex of positive curvature force degree three.**
Verbatim the `11 -> 7` copy of `work/dev-sec8-local.lean`'s `two_eleven_deg_three`:
`K(v) <= 1 - k/2 + 2/7 + (k-2)/3 = 13/21 - k/6`, so `k < 26/7` and `k = 3`. -/
private theorem two_seven_deg_three (r : Equiv.Perm G.Dart) (v : Fin n)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : 0 < curvature r v)
    (hdeg3 : 3 ≤ Nat.card (G.neighborSet v))
    (d1 d2 : G.Dart) (hd1 : d1.fst = v) (hd2 : d2.fst = v)
    (hs1 : 7 ≤ faceSize r d1) (hs2 : 7 ≤ faceSize r d2) (hne : d1 ≠ d2) :
    Nat.card (G.neighborSet v) = 3 := by
  classical
  have hsub : ({d1, d2} : Finset G.Dart) ⊆
      Finset.univ.filter (fun d : G.Dart => d.fst = v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
  have hpair : ∑ d ∈ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹ ≤ 2 / 7 := by
    rw [Finset.sum_pair hne]
    have b1 : (faceSize r d1 : ℚ)⁻¹ ≤ 1 / (7 : ℕ) :=
      inv_le_one_div_of_le (faceSize r d1) 7 (by norm_num) hs1
    have b2 : (faceSize r d2 : ℚ)⁻¹ ≤ 1 / (7 : ℕ) :=
      inv_le_one_div_of_le (faceSize r d2) 7 (by norm_num) hs2
    norm_num at b1 b2
    linarith
  have hrest : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      ≤ (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart)).card : ℚ)) * (1 / 3) := by
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart), (1 : ℚ) / 3 := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          have := inv_le_one_div_of_le (faceSize r d) 3 (by norm_num) (hf d)
          norm_num at this
          exact this
      _ = (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart)).card : ℚ)) * (1 / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      + ∑ d ∈ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ :=
    Finset.sum_sdiff hsub
  have hcard : (Finset.univ.filter (fun d : G.Dart => d.fst = v)
      \ ({d1, d2} : Finset G.Dart)).card + 2
      = Nat.card (G.neighborSet v) := by
    rw [← darts_card_eq_deg (G := G) v, ← Finset.card_pair hne]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcardq : (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
      \ ({d1, d2} : Finset G.Dart)).card : ℚ)) + 2
      = (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hcard
  rw [curvature_eq] at hpos
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 4 := by linarith
  have hlt' : Nat.card (G.neighborSet v) < 4 := by exact_mod_cast hlt
  omega

/-- `d.symm` starts where `d` ends. -/
private theorem dart_symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl

/-- **A 7-face's boundary walk does not return to its starting vertex after three steps.**  This is
the case the pentagon argument does not reach (`archive/section-7-count-design.md` §2b): if
`v 0 = v 3` then the four darts `g 0`, `g 3`, `(g 2).symm`, `(g 6).symm` all start at `v 0` and are
pairwise distinct, so `deg (v 0) >= 4`; but `g 0` and `g 3` are two distinct darts of face size
seven at `v 0`, so `two_seven_deg_three` gives `deg (v 0) = 3`. -/
private theorem face_step_three_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h7 : faceSize r d = 7) :
    ((faceSuccessor r)^[3] d).fst ≠ d.fst := by
  classical
  intro h
  have hclose : (faceSuccessor r)^[7] d = d := faceSuccessor_seven r d h7
  -- the four darts at `v = d.fst`
  have hstep : ∀ i : ℕ, faceSuccessor r ((faceSuccessor r)^[i] d) = (faceSuccessor r)^[i + 1] d :=
    fun i => (Function.iterate_succ_apply' _ _ _).symm
  have h2fst : ((faceSuccessor r)^[2] d).symm.fst = d.fst := by
    show ((faceSuccessor r)^[2] d).snd = d.fst
    rw [← faceSuccessor_fst_eq_snd r hrot, hstep 2]
    exact h
  have h6fst : ((faceSuccessor r)^[6] d).symm.fst = d.fst := by
    show ((faceSuccessor r)^[6] d).snd = d.fst
    rw [← faceSuccessor_fst_eq_snd r hrot, hstep 6]
    rw [hclose]
  -- pairwise distinctness
  have h03 : (faceSuccessor r)^[0] d ≠ (faceSuccessor r)^[3] d :=
    face_dart_ne r d 7 h7 0 3 (by omega) (by omega) (by omega)
  have h03' : d ≠ (faceSuccessor r)^[3] d := by simpa using h03
  have h26 : (faceSuccessor r)^[2] d ≠ (faceSuccessor r)^[6] d :=
    face_dart_ne r d 7 h7 2 6 (by omega) (by omega) (by omega)
  have h26' : ((faceSuccessor r)^[2] d).symm ≠ ((faceSuccessor r)^[6] d).symm := by
    intro hx
    exact h26 (SimpleGraph.Dart.symm_involutive.injective hx)
  have h02 : d ≠ ((faceSuccessor r)^[2] d).symm := by
    intro hx
    -- `d.symm = g 2` gives `v 2 = v 1`
    have hd2 : d.symm = (faceSuccessor r)^[2] d :=
      (congrArg SimpleGraph.Dart.symm hx).trans (SimpleGraph.Dart.symm_involutive _)
    refine face_step_one_ne r hrot (faceSuccessor r d) ?_
    have e1 : ((faceSuccessor r)^[2] d).fst = d.snd := by rw [← hd2, dart_symm_fst]
    have e2 : (faceSuccessor r d).fst = d.snd := faceSuccessor_fst_eq_snd r hrot d
    exact e1.trans e2.symm
  have h06 : d ≠ ((faceSuccessor r)^[6] d).symm := by
    intro hx
    have hd6 : d.symm = (faceSuccessor r)^[6] d :=
      (congrArg SimpleGraph.Dart.symm hx).trans (SimpleGraph.Dart.symm_involutive _)
    refine face_step_two_ne r hrot hdeg3 ((faceSuccessor r)^[6] d) ?_
    have hg7 : faceSuccessor r ((faceSuccessor r)^[6] d) = d := by
      rw [hstep 6]; simpa using hclose
    have hback : (faceSuccessor r)^[2] ((faceSuccessor r)^[6] d) = faceSuccessor r d := by
      show faceSuccessor r (faceSuccessor r ((faceSuccessor r)^[6] d)) = faceSuccessor r d
      rw [hg7]
    have e1 : (faceSuccessor r d).fst = d.snd := faceSuccessor_fst_eq_snd r hrot d
    have e2 : ((faceSuccessor r)^[6] d).fst = d.snd := by rw [← hd6, dart_symm_fst]
    exact (congrArg (fun x : G.Dart => x.fst) hback).trans (e1.trans e2.symm)
  have h32 : (faceSuccessor r)^[3] d ≠ ((faceSuccessor r)^[2] d).symm := by
    intro hx
    have hd2 : ((faceSuccessor r)^[3] d).symm = (faceSuccessor r)^[2] d :=
      (congrArg SimpleGraph.Dart.symm hx).trans (SimpleGraph.Dart.symm_involutive _)
    refine face_step_two_ne r hrot hdeg3 ((faceSuccessor r)^[2] d) ?_
    have e1 : ((faceSuccessor r)^[4] d).fst = ((faceSuccessor r)^[3] d).snd :=
      faceSuccessor_fst_eq_snd r hrot ((faceSuccessor r)^[3] d)
    have e2 : ((faceSuccessor r)^[2] d).fst = ((faceSuccessor r)^[3] d).snd := by
      rw [← hd2, dart_symm_fst]
    exact e1.trans e2.symm
  have h36 : (faceSuccessor r)^[3] d ≠ ((faceSuccessor r)^[6] d).symm := by
    intro hx
    have hd6 : ((faceSuccessor r)^[3] d).symm = (faceSuccessor r)^[6] d :=
      (congrArg SimpleGraph.Dart.symm hx).trans (SimpleGraph.Dart.symm_involutive _)
    refine face_step_two_ne r hrot hdeg3 ((faceSuccessor r)^[4] d) ?_
    have e1 : ((faceSuccessor r)^[6] d).fst = ((faceSuccessor r)^[3] d).snd := by
      rw [← hd6, dart_symm_fst]
    have e2 : ((faceSuccessor r)^[4] d).fst = ((faceSuccessor r)^[3] d).snd :=
      faceSuccessor_fst_eq_snd r hrot ((faceSuccessor r)^[3] d)
    exact e1.trans e2.symm
  -- four distinct darts at `d.fst`
  have hsub : ({d, (faceSuccessor r)^[3] d, ((faceSuccessor r)^[2] d).symm,
      ((faceSuccessor r)^[6] d).symm} : Finset G.Dart) ⊆
      Finset.univ.filter (fun x : G.Dart => x.fst = d.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact h
    · exact h2fst
    · exact h6fst
  have hn1 : d ∉ ({(faceSuccessor r)^[3] d, ((faceSuccessor r)^[2] d).symm,
      ((faceSuccessor r)^[6] d).symm} : Finset G.Dart) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h03', h02, h06⟩
  have hn2 : (faceSuccessor r)^[3] d ∉ (({((faceSuccessor r)^[2] d).symm,
      ((faceSuccessor r)^[6] d).symm}) : Finset G.Dart) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h32, h36⟩
  have hn3 : ((faceSuccessor r)^[2] d).symm ∉
      (({((faceSuccessor r)^[6] d).symm}) : Finset G.Dart) := by
    simp only [Finset.mem_singleton]
    exact h26'
  have hcard4 : ({d, (faceSuccessor r)^[3] d, ((faceSuccessor r)^[2] d).symm,
      ((faceSuccessor r)^[6] d).symm} : Finset G.Dart).card = 4 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_singleton]
  have hle : 4 ≤ Nat.card (G.neighborSet d.fst) := by
    rw [← darts_card_eq_deg (G := G) d.fst, ← hcard4]
    exact Finset.card_le_card hsub
  have hdeg : Nat.card (G.neighborSet d.fst) = 3 :=
    two_seven_deg_three r d.fst hf (hpos _) (hdeg3 _) d ((faceSuccessor r)^[3] d) rfl h
      h7.ge (by rw [faceSize_iterate]; exact h7.ge) h03'
  omega

/-- **A 7-face's boundary walk does not return to its starting vertex before closing up.**  The §7
analogue of `pent_step_ne`: `t = 1, 2` are the generic steps, `t = 3` is `face_step_three_ne`, and
`t = 4, 5, 6` are those three read backwards from the closing-up `faceSuccessor_seven`. -/
private theorem sec7_step_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h7 : faceSize r d = 7)
    (t : ℕ) (ht : 0 < t) (ht7 : t < 7) :
    ((faceSuccessor r)^[t] d).fst ≠ d.fst := by
  have hclose : (faceSuccessor r)^[7] d = d := faceSuccessor_seven r d h7
  interval_cases t
  · simpa using face_step_one_ne r hrot d
  · exact face_step_two_ne r hrot hdeg3 d
  · exact face_step_three_ne r hrot hf hpos hdeg3 d h7
  · intro hcontra
    refine face_step_three_ne r hrot hf hpos hdeg3 ((faceSuccessor r)^[4] d) ?_ ?_
    · rw [faceSize_iterate]; exact h7
    · have hback : (faceSuccessor r)^[3] ((faceSuccessor r)^[4] d) = d := by
        rw [← Function.iterate_add_apply]
        simpa using hclose
      rw [hback]
      exact hcontra.symm
  · intro hcontra
    refine face_step_two_ne r hrot hdeg3 ((faceSuccessor r)^[5] d) ?_
    have hback : (faceSuccessor r)^[2] ((faceSuccessor r)^[5] d) = d := by
      rw [← Function.iterate_add_apply]
      simpa using hclose
    rw [hback]
    exact hcontra.symm
  · intro hcontra
    refine face_step_one_ne r hrot ((faceSuccessor r)^[6] d) ?_
    have hback : faceSuccessor r ((faceSuccessor r)^[6] d) = d := by
      have hs : (faceSuccessor r)^[6 + 1] d = faceSuccessor r ((faceSuccessor r)^[6] d) :=
        Function.iterate_succ_apply' (faceSuccessor r) 6 d
      rw [← hs]
      simpa using hclose
    rw [hback]
    exact hcontra.symm

/-- **The seven boundary vertices of a 7-face are pairwise distinct.** -/
private theorem sec7_vertices_distinct (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h7 : faceSize r d = 7) :
    ∀ i j, i < 7 → j < 7 → i ≠ j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
  have key : ∀ i j, i < 7 → j < 7 → i < j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
    intro i j _ hj hij
    have hbase : faceSize r ((faceSuccessor r)^[i] d) = 7 := by
      rw [faceSize_iterate]; exact h7
    have hstep : (faceSuccessor r)^[j - i] ((faceSuccessor r)^[i] d)
        = (faceSuccessor r)^[j] d := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have hne := sec7_step_ne r hrot hf hpos hdeg3 ((faceSuccessor r)^[i] d) hbase (j - i)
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

/-- **Localisation of the charge sum over a 7-face.**  A function vanishing at every vertex the
face does not visit has `finsum` equal to the seven-term sum along the boundary walk.  The
conclusion does not mention `d`, so it may be re-derived from any boundary dart of the same face --
this is what lets the cases of section 7 be stated with the base point rotated. -/
private theorem sec7_sum_localise (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h7 : faceSize r d = 7)
    (F : Fin n → ℚ)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0) :
    (∑ᶠ v, F v) = ∑ i ∈ Finset.range 7, F ((faceSuccessor r)^[i] d).fst := by
  classical
  have hinj : ∀ x ∈ Finset.range 7, ∀ y ∈ Finset.range 7,
      ((faceSuccessor r)^[x] d).fst = ((faceSuccessor r)^[y] d).fst → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact sec7_vertices_distinct r hrot hf hpos hdeg3 d h7 x y (Finset.mem_range.1 hx)
      (Finset.mem_range.1 hy) hne hxy
  have himg : ∑ v ∈ (Finset.range 7).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
      = ∑ i ∈ Finset.range 7, F ((faceSuccessor r)^[i] d).fst := Finset.sum_image hinj
  rw [finsum_eq_sum_of_fintype, ← himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  refine hz x ?_
  rintro ⟨e, hev, hq⟩
  obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d x).1 ⟨e, hev, hq⟩
  rw [h7] at hi
  exact hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hiv⟩)

/-! #### Section 7, layer 1: which face vectors the counting argument can see

`archive/section-7-count-design.md` section 1, 'table completeness': with `7` in the face vector
and positive curvature, the admissible vectors are the degree-three `{7,p,q}` with
`1/p + 1/q > 5/14` and the three degree-four vectors `{3,3,3,7}`, `{3,3,4,7}`, `{3,3,5,7}` (degree
five is impossible).  Exactly ten of them contain a `4`, an `8` or a `9`, which by the support row
of the shipped statement are the only ones where the pairing can be nonzero. -/

/-- The casts the curvature evaluators leave behind on the entries used in section 7. -/
private theorem inv_three_cast : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num

private theorem inv_four_cast : ((4 : ℕ) : ℚ)⁻¹ = 1 / 4 := by norm_num

private theorem inv_seven_cast : ((7 : ℕ) : ℚ)⁻¹ = 1 / 7 := by norm_num

private theorem inv_eight_cast : ((8 : ℕ) : ℚ)⁻¹ = 1 / 8 := by norm_num

private theorem inv_nine_cast : ((9 : ℕ) : ℚ)⁻¹ = 1 / 9 := by norm_num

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

/-- **The ten rows of table 7.1.**  A vertex of positive curvature incident to a 7-face (so `7` is
one of its face sizes) whose face vector contains a `4`, an `8` or a `9` has one of the ten face
vectors of table 7.1.  Proved from `0 < curvature` alone, with no appeal to Table 2.1: pull the `7`
and the special entry `s` off the vector; a remaining multiset of size three (degree five) is
impossible because `1/7 + 1/4 + 1 - 3/2 < 0`, of size two (degree four) forces `s = 4` and two
further entries `3`, and of size one (degree three) leaves `1/b > 1/2 - 1/7 - 1/s`, i.e. `b <= 9`
for `s = 4` and `b <= 4` for `s = 8, 9`. -/
private theorem sec7_vertex_classify (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h7 : 7 ∈ m) (hsp : 4 ∈ m ∨ 8 ∈ m ∨ 9 ∈ m) :
    m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {4, 7, 8} ∨ m = {4, 7, 9} ∨ m = {3, 7, 8} ∨ m = {3, 7, 9} ∨ m = {3, 3, 4, 7} := by
  classical
  obtain ⟨s, hs, hsm⟩ : ∃ s, (s = 4 ∨ s = 8 ∨ s = 9) ∧ s ∈ m := by
    rcases hsp with h | h | h
    · exact ⟨4, Or.inl rfl, h⟩
    · exact ⟨8, Or.inr (Or.inl rfl), h⟩
    · exact ⟨9, Or.inr (Or.inr rfl), h⟩
  have h7s : (7 : ℕ) ≠ s := by rcases hs with rfl | rfl | rfl <;> norm_num
  obtain ⟨m', hm'⟩ := two_mem_split m 7 s h7s h7 hsm
  have hcard : m.card = Nat.card (G.neighborSet v) := face_vector_card r v m hm
  have hlo : 3 ≤ m.card := by rw [hcard]; exact hdeg3 v
  have hhi : m.card ≤ 5 := by rw [hcard]; exact deg_le_five r v hf (hpos v)
  have hc' : m.card = m'.card + 2 := by
    rw [hm', Multiset.card_cons, Multiset.card_cons]
  have hlo' : 1 ≤ m'.card := by omega
  have hhi' : m'.card ≤ 3 := by omega
  have hK := hpos v
  interval_cases hcm : (Multiset.card m')
  · -- degree three: `m = {7, s, b}`
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {7, s, b} := by rw [hm, hm', hb]; simp only [Multiset.insert_eq_cons]
    have hb3 : 3 ≤ b := mem_face_vector_ge_three r hf v m hm b (by rw [hm', hb]; simp)
    rw [curv_triple r v 7 s b hmv, inv_seven_cast] at hK
    rcases hs with rfl | rfl | rfl
    · rw [inv_four_cast] at hK
      have hbnd : b ≤ 9 := by
        by_contra hc
        have hb10 : 10 ≤ b := by omega
        have hbq : ((b : ℕ) : ℚ)⁻¹ ≤ 1 / 10 := inv_le_one_div_of_le _ 10 (by norm_num) hb10
        norm_num at hbq
        linarith
      interval_cases b <;> rw [hm', hb] <;> decide
    · rw [inv_eight_cast] at hK
      have hbnd : b ≤ 4 := by
        by_contra hc
        have hb5 : 5 ≤ b := by omega
        have hbq : ((b : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := inv_le_one_div_of_le _ 5 (by norm_num) hb5
        norm_num at hbq
        linarith
      interval_cases b <;> rw [hm', hb] <;> decide
    · rw [inv_nine_cast] at hK
      have hbnd : b ≤ 4 := by
        by_contra hc
        have hb5 : 5 ≤ b := by omega
        have hbq : ((b : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := inv_le_one_div_of_le _ 5 (by norm_num) hb5
        norm_num at hbq
        linarith
      interval_cases b <;> rw [hm', hb] <;> decide
  · -- degree four: `m = {7, s, x, y}`
    obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {7, s, x, y} := by rw [hm, hm', hxy]; simp only [Multiset.insert_eq_cons]
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf v m hm x (by rw [hm', hxy]; simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf v m hm y (by rw [hm', hxy]; simp)
    rw [curv_quad r v 7 s x y hmv, inv_seven_cast] at hK
    rcases hs with rfl | rfl | rfl
    · rw [inv_four_cast] at hK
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
        have hy' : y = 3 := by
          by_contra hc
          have hy4 : 4 ≤ y := by omega
          have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hy4
          norm_num at hyq
          linarith
        subst hy'
        rw [hm', hxy]; decide
      · subst hy
        rw [inv_three_cast] at hK
        have hx' : x = 3 := by
          by_contra hc
          have hx4 : 4 ≤ x := by omega
          have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hx4
          norm_num at hxq
          linarith
        subst hx'
        rw [hm', hxy]; decide
    · exfalso
      rw [inv_eight_cast] at hK
      have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
      have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
      norm_num at hxq hyq
      linarith
    · exfalso
      rw [inv_nine_cast] at hK
      have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
      have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
      norm_num at hxq hyq
      linarith
  · -- degree five is impossible
    exfalso
    obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {7, s, x, y, z} := by rw [hm, hm', hxyz]; simp only [Multiset.insert_eq_cons]
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf v m hm x (by rw [hm', hxyz]; simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf v m hm y (by rw [hm', hxyz]; simp)
    have hz3 : 3 ≤ z := mem_face_vector_ge_three r hf v m hm z (by rw [hm', hxyz]; simp)
    have hs4 : 4 ≤ s := by rcases hs with rfl | rfl | rfl <;> norm_num
    have hsq : ((s : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hs4
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hzq : ((z : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hz3
    rw [curv_quint r v 7 s x y z hmv, inv_seven_cast] at hK
    norm_num at hsq hxq hyq hzq
    linarith

/-! #### Section 7, layer 2: the local curvature facts

`archive/section-7-count-design.md` section 2.  Edge `i` is *big* if `8 <= s i`; a big edge forces
its endpoints to have degree three with a face of size at most four across the other boundary edge,
so no corner has two big edges and the big edges form an independent set of the boundary cycle. -/

/-- **A big face across one `sigma`-edge forces a degree-three corner with a face of size at most
four across the other one.**  The `14 -> 8`, `5 -> 7` analogue of `pent_corner_big`: degree four
would give `K <= 1/7 + 1/8 + 2/3 - 1 < 0`, and then `0 < K` forces
`1/|face p.symm| > 1/2 - 1/7 - 1/8 = 13/56`, i.e. `|face p.symm| <= 4`. -/
private theorem sec7_corner_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hbig : 8 ≤ faceSize r g.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {7, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r p.symm ≤ 4 := by
  classical
  have hb : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 8 :=
    inv_le_one_div_of_le _ 8 (by norm_num) hbig
  have ha3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  have ha : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h7] at h3
    refine ⟨h3, ?_⟩
    by_contra hge
    have hge5 : (5 : ℕ) ≤ faceSize r p.symm := by omega
    have ha5 : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
      inv_le_one_div_of_le _ 5 (by norm_num) hge5
    have hK := hpos g.fst
    rw [curv_triple r g.fst 7 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h7] at h4
    rw [curv_quad r g.fst 7 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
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
    rw [h7] at h5'
    rw [curv_quint r g.fst 7 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith

/-- **No two big faces at one corner of a 7-face.**  Hence the big edges form an independent set of
the boundary cycle, so at most three of the seven boundary edges are big -- the §7 analogue of the
paper's `2L = A + B`, with no parity argument. -/
private theorem sec7_no_two_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hbig : 8 ≤ faceSize r g.symm) (hbig' : 8 ≤ faceSize r p.symm) : False := by
  have := (sec7_corner_big r hrot hf hpos hdeg3 p g hpg h7 hbig).2
  omega

/-- Rotating a three-element multiset literal, so that a corner's face vector can be matched
against the rows of the shipped statement, which list the small entries first. -/
private theorem triple_rotate (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {z, x, y} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Swapping the first two entries of a three-element multiset literal. -/
private theorem triple_swap (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {y, x, z} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- **The type of a corner with one big edge.**  An endpoint of a big edge has face vector
`{3, 7, b}` or `{4, 7, b}` with `b = |face g.symm|`, and in the second case `b <= 9`, i.e. the edge
is *counted*.  So a dead edge (`10 <= b`) has both endpoints of type `{3, 7, b}`, which the support
row of the shipped statement sends to `phi = 0`. -/
private theorem sec7_corner_type (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hbig : 8 ≤ faceSize r g.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 7, faceSize r g.symm}
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
          = {4, 7, faceSize r g.symm} ∧ faceSize r g.symm ≤ 9) := by
  obtain ⟨hvec, hle4⟩ := sec7_corner_big r hrot hf hpos hdeg3 p g hpg h7 hbig
  have h3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  interval_cases hp : (faceSize r p.symm)
  · exact Or.inl (by rw [hvec, triple_rotate])
  · refine Or.inr ⟨by rw [hvec, triple_rotate], ?_⟩
    by_contra hge
    have hge10 : (10 : ℕ) ≤ faceSize r g.symm := by omega
    have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 10 :=
      inv_le_one_div_of_le _ 10 (by norm_num) hge10
    have hK := hpos g.fst
    rw [curv_triple r g.fst 7 (faceSize r g.symm) 4 hvec] at hK
    norm_num at hK
    linarith

/-- **No corner of a 7-face has a 7-face across both of its boundary edges.**  The `{7,7,7}`
multiset step of `archive/section-7-A4-gap.md` section 3, which closes the gap-1 configuration of
case II b: such a corner would have `K <= 3/7 - 1/2 < 0` at degree three and less at higher
degree. -/
private theorem sec7_no_three_sevens (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hs : faceSize r g.symm = 7) (hsp : faceSize r p.symm = 7) : False := by
  classical
  have hK := hpos g.fst
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h7, hs, hsp] at h3
    rw [curv_triple r g.fst 7 7 7 h3] at hK
    norm_num at hK
  · have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    rw [h7, hs, hsp] at h4
    rw [curv_quad r g.fst 7 7 x 7 h4] at hK
    norm_num at hK
    linarith
  · have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    rw [h7, hs, hsp] at h5'
    rw [curv_quint r g.fst 7 7 x y 7 h5'] at hK
    norm_num at hK
    linarith

/-! #### Section 7, layer 3: the exact charge of each of the ten rows

`archive/section-7-count-design.md` section 1.  `cv(m) = K(m) - 2/209` is a rational determined by
the face vector; the ten lemmas below evaluate it on the ten rows of table 7.1, and the charge
lemmas after them turn those values plus the shipped row clauses into the lower bounds
`c1 = -295/52668`, `c7 = 153/11704` and `cB = 2047/52668` the counting argument uses. -/

/-- `cv({3,4,7}) = 3803/17556 = 0.2166`. -/
private theorem sec7_cv_347 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {3, 4, 7}) : curvature r v - 2 / 209 = 3803 / 17556 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 4, 7} := by rw [hm, hrow]
  rw [curv_triple r v 3 4 7 hmv]
  norm_num

/-- `cv({4,4,7}) = 195/1463 = 0.1333`. -/
private theorem sec7_cv_447 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {4, 4, 7}) : curvature r v - 2 / 209 = 195 / 1463 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {4, 4, 7} := by rw [hm, hrow]
  rw [curv_triple r v 4 4 7 hmv]
  norm_num

/-- `cv({4,5,7}) = 2437/29260 = 0.0833`. -/
private theorem sec7_cv_457 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {4, 5, 7}) : curvature r v - 2 / 209 = 2437 / 29260 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {4, 5, 7} := by rw [hm, hrow]
  rw [curv_triple r v 4 5 7 hmv]
  norm_num

/-- `cv({4,6,7}) = 877/17556 = 0.0500`. -/
private theorem sec7_cv_467 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {4, 6, 7}) : curvature r v - 2 / 209 = 877 / 17556 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {4, 6, 7} := by rw [hm, hrow]
  rw [curv_triple r v 4 6 7 hmv]
  norm_num

/-- `cv({4,7,7}) = 153/5852 = 0.0261`, the smallest positive value among the rows with a `4` and
no big face. -/
private theorem sec7_cv_477 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {4, 7, 7}) : curvature r v - 2 / 209 = 153 / 5852 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {4, 7, 7} := by rw [hm, hrow]
  rw [curv_triple r v 4 7 7 hmv]
  norm_num

/-- `cv({4,7,8}) = 97/11704 = 0.0083`. -/
private theorem sec7_cv_478 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {4, 7, 8}) : curvature r v - 2 / 209 = 97 / 11704 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {4, 7, 8} := by rw [hm, hrow]
  rw [curv_triple r v 4 7 8 hmv]
  norm_num

/-- `cv({4,7,9}) = -295/52668 = -0.0056`.  **The only negative row of table 7.1**, and the
shipped statement gives it `phi = 1` exactly, so its charge is exactly `c1`. -/
private theorem sec7_cv_479 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {4, 7, 9}) : curvature r v - 2 / 209 = -(295 / 52668) := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {4, 7, 9} := by rw [hm, hrow]
  rw [curv_triple r v 4 7 9 hmv]
  norm_num

/-- `cv({3,7,8}) = 3217/35112 = 0.0916`. -/
private theorem sec7_cv_378 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {3, 7, 8}) : curvature r v - 2 / 209 = 3217 / 35112 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 7, 8} := by rw [hm, hrow]
  rw [curv_triple r v 3 7 8 hmv]
  norm_num

/-- `cv({3,7,9}) = 2047/26334 = 0.0777`, the smallest value among the two `B`-rows. -/
private theorem sec7_cv_379 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {3, 7, 9}) : curvature r v - 2 / 209 = 2047 / 26334 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 7, 9} := by rw [hm, hrow]
  rw [curv_triple r v 3 7 9 hmv]
  norm_num

/-- `cv({3,3,4,7}) = 877/17556 = 0.0500`, the same value as `{4,6,7}`. -/
private theorem sec7_cv_3347 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (hrow : m = {3, 3, 4, 7}) : curvature r v - 2 / 209 = 877 / 17556 := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 3, 4, 7} := by rw [hm, hrow]
  rw [curv_quad r v 3 3 4 7 hmv]
  norm_num

/-- **Every corner except a `{4,7,9}` one has non-negative charge.**  Either the support row of the
shipped statement makes `phi` vanish, or table 7.1 applies and nine of its ten rows have
`cv >= 0`; the pairing is non-negative by `hq0`.  This is the only place the counting argument
needs for case I of `archive/section-7-count-design.md` section 3. -/
private theorem sec7_c_nonneg (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h7 : 7 ∈ m) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → 8 ∉ m → 9 ∉ m → q = 0) (hn479 : m ≠ {4, 7, 9}) :
    0 ≤ (curvature r v - 2 / 209) * q := by
  classical
  by_cases hsp : 4 ∈ m ∨ 8 ∈ m ∨ 9 ∈ m
  · refine mul_nonneg ?_ hq0
    rcases sec7_vertex_classify r hf hpos hdeg3 v m hm h7 hsp with
      h | h | h | h | h | h | h | h | h | h
    · rw [sec7_cv_347 r v m hm h]; norm_num
    · rw [sec7_cv_447 r v m hm h]; norm_num
    · rw [sec7_cv_457 r v m hm h]; norm_num
    · rw [sec7_cv_467 r v m hm h]; norm_num
    · rw [sec7_cv_477 r v m hm h]; norm_num
    · rw [sec7_cv_478 r v m hm h]; norm_num
    · exact absurd h hn479
    · rw [sec7_cv_378 r v m hm h]; norm_num
    · rw [sec7_cv_379 r v m hm h]; norm_num
    · rw [sec7_cv_3347 r v m hm h]; norm_num
  · simp only [not_or] at hsp
    rw [hsupp hsp.1 hsp.2.1 hsp.2.2, mul_zero]

/-- **The universal lower bound `c1 = -295/52668 = -0.0056011` of section 7.**  Only `{4,7,9}` has
negative `cv`, and there the shipped statement pins `phi = 1`, so the charge is exactly `c1`. -/
private theorem sec7_c_lower (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h7 : 7 ∈ m) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → 8 ∉ m → 9 ∉ m → q = 0)
    (hone : m = {4, 7, 8} ∨ m = {4, 7, 9} → q = 1) :
    -(295 / 52668 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  by_cases h479 : m = {4, 7, 9}
  · rw [sec7_cv_479 r v m hm h479, hone (Or.inr h479)]
    norm_num
  · have := sec7_c_nonneg r hf hpos hdeg3 v m hm h7 q hq0 hsupp h479
    linarith

/-- **The `B`-rows of section 7**: a `{3,7,a}` corner with `a` in `{8,9}` has charge at least
`cB = 2047/52668 = 0.0388661`, the paper's `0.0388`. -/
private theorem sec7_c_B (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hrow : m = {3, 7, 8} ∨ m = {3, 7, 9})
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q) :
    (2047 / 52668 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  have hq2 : (1 : ℚ) / 2 ≤ q := by
    refine hhalf ?_
    rcases hrow with h | h
    · iterate 5 refine Or.inr ?_
      exact Or.inl h
    · iterate 6 refine Or.inr ?_
      exact h
  rcases hrow with h | h
  · rw [sec7_cv_378 r v m hm h]; linarith
  · rw [sec7_cv_379 r v m hm h]; linarith

/-- **A corner with a square and no big face has charge at least `c7 = 153/11704 = 0.0130725`**
(the paper's `0.013`), attained only at `{4,7,7}`. -/
private theorem sec7_c_four (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h7 : 7 ∈ m) (h4 : 4 ∈ m) (h8 : 8 ∉ m) (h9 : 9 ∉ m) (q : ℚ)
    (h3347 : m = {3, 3, 4, 7} → 1 / 2 ≤ q)
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q) :
    (153 / 11704 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  rcases sec7_vertex_classify r hf hpos hdeg3 v m hm h7 (Or.inl h4) with
    h | h | h | h | h | h | h | h | h | h
  · have hq2 : (1 : ℚ) / 2 ≤ q := hhalf (Or.inl h)
    rw [sec7_cv_347 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 1 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_447 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 2 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_457 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 3 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_467 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 4 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_477 r v m hm h]; linarith
  · exfalso; apply h8; rw [h]; decide
  · exfalso; apply h9; rw [h]; decide
  · exfalso; apply h8; rw [h]; decide
  · exfalso; apply h9; rw [h]; decide
  · have hq2 : (1 : ℚ) / 2 ≤ q := h3347 h
    rw [sec7_cv_3347 r v m hm h]; linarith

/-- **The same corner, once `{4,7,7}` is excluded, has charge at least `877/35112 = 0.0249772`.**
This is the step case II b of the design uses to upgrade one of two square corners once the
`{7,7,7}` lemma rules out both of them being `{4,7,7}`. -/
private theorem sec7_c_four_big (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h7 : 7 ∈ m) (h4 : 4 ∈ m) (h8 : 8 ∉ m) (h9 : 9 ∉ m) (hne : m ≠ {4, 7, 7}) (q : ℚ)
    (h3347 : m = {3, 3, 4, 7} → 1 / 2 ≤ q)
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q) :
    (877 / 35112 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  rcases sec7_vertex_classify r hf hpos hdeg3 v m hm h7 (Or.inl h4) with
    h | h | h | h | h | h | h | h | h | h
  · have hq2 : (1 : ℚ) / 2 ≤ q := hhalf (Or.inl h)
    rw [sec7_cv_347 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 1 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_447 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 2 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_457 r v m hm h]; linarith
  · have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 3 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_467 r v m hm h]; linarith
  · exact absurd h hne
  · exfalso; apply h8; rw [h]; decide
  · exfalso; apply h9; rw [h]; decide
  · exfalso; apply h8; rw [h]; decide
  · exfalso; apply h9; rw [h]; decide
  · have hq2 : (1 : ℚ) / 2 ≤ q := h3347 h
    rw [sec7_cv_3347 r v m hm h]; linarith

/-- **A corner with a square across both of its boundary edges has charge at least
`195/2926 = 0.0666439`.**  Its face vector is `{4,4,7}`: a `{4,4}` pair fits none of the three
degree-four rows, so the corner has degree three. -/
private theorem sec7_c_two_squares (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hrow : m = {4, 4, 7})
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q) :
    (195 / 2926 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  have hq2 : (1 : ℚ) / 2 ≤ q := by
    refine hhalf ?_
    iterate 1 refine Or.inr ?_
    exact Or.inl hrow
  rw [sec7_cv_447 r v m hm hrow]
  linarith

/-- **A `{4,7,8}` corner has charge exactly `97/11704 = 0.0082878`** (the shipped statement pins
`phi = 1` there).  Case I of the design pairs the two endpoints of an 8-edge to reach
`2 * 97/11704 = 0.0165756`. -/
private theorem sec7_c_478 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hrow : m = {4, 7, 8}) (hone : m = {4, 7, 8} ∨ m = {4, 7, 9} → q = 1) :
    (97 / 11704 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  rw [sec7_cv_478 r v m hm hrow, hone (Or.inl hrow)]
  norm_num

/-! #### Section 7, layer 4: the bridges between boundary edges and face vectors

`archive/section-7-count-design.md` section 2.  The case analysis argues about the *edges* of the
heptagon while the shipped statement speaks about the *face vectors* of its corners; these are the
translations, all of them the `5 -> 7`, `14 -> 8`, `19 -> 9` analogues of the section 6 layer-2 and
layer-3 lemmas. -/

/-- The size of any face at `v` is an entry of `v`'s face vector. -/
private theorem faceSize_mem_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (e : G.Dart) (he : e.fst = v) : faceSize r e ∈ m := by
  classical
  rw [← hm]
  refine Multiset.mem_map_of_mem _ ?_
  simp [he]

/-- **The face across a boundary edge is a face at the near endpoint too.**  The slot `rotation g`
carries it, and `rotation` fixes the source vertex. -/
private theorem sec7_edge_face_mem (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : faceSize r g.symm ∈ m := by
  have h := faceSize_mem_vector r g.fst m hm (r g) (rotation_preserves_fst r hrot g)
  rwa [faceSize_rotation_eq_symm] at h

/-- The 7-face itself is an entry of every one of its corners' face vectors, which is what feeds
`7 ∈ m` to `sec7_vertex_classify`. -/
private theorem sec7_seven_mem (r : Equiv.Perm G.Dart) (g : G.Dart) (h7 : faceSize r g = 7)
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : 7 ∈ m := by
  have h := faceSize_mem_vector r g.fst m hm g rfl
  rwa [h7] at h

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

/-- **A non-7 entry of a degree-three corner's face vector is the face across one of its two
boundary edges.**  Used contrapositively: a corner whose two boundary edges are both of size at
most seven has no `8` and no `9` in its face vector, which is the hypothesis of `sec7_c_four`. -/
private theorem sec7_corner_mem_edge (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) (hcard : m.card = 3) (a : ℕ) (ha : a ∈ m) (ha7 : a ≠ 7) :
    faceSize r g.symm = a ∨ faceSize r p.symm = a := by
  have hdeg : Nat.card (G.neighborSet g.fst) = 3 := by
    rw [← face_vector_card r g.fst m hm]; exact hcard
  have hvec := corner_vector_deg3 r hrot p g hpg hdeg
  rw [hm, h7] at hvec
  rw [hvec] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with h | h | h
  · exact absurd h ha7
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- **A corner whose two boundary edges are small carries no big face at all.**  The four rows of
table 7.1 with an `8` or a `9` all have three entries, so `sec7_corner_mem_edge` puts that entry
across one of the two boundary edges. -/
private theorem sec7_corner_no_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : faceSize r g.symm ≤ 7) (hin : faceSize r p.symm ≤ 7) : 8 ∉ m ∧ 9 ∉ m := by
  classical
  have key : ∀ a : ℕ, (a = 8 ∨ a = 9) → a ∈ m → False := by
    intro a ha ham
    have hsp : 4 ∈ m ∨ 8 ∈ m ∨ 9 ∈ m := by
      rcases ha with rfl | rfl
      · exact Or.inr (Or.inl ham)
      · exact Or.inr (Or.inr ham)
    have ha8 : 8 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    have ha9 : a ≤ 9 := by rcases ha with rfl | rfl <;> norm_num
    have hcard : m.card = 3 := by
      rcases sec7_vertex_classify r hf hpos hdeg3 g.fst m hm
        (sec7_seven_mem r g h7 m hm) hsp with
        h | h | h | h | h | h | h | h | h | h
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · exfalso
        rw [h] at ham
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ham
        omega
    rcases sec7_corner_mem_edge r hrot p g hpg h7 m hm hcard a ham (by omega) with h | h
    · omega
    · omega
  exact ⟨fun h => key 8 (Or.inl rfl) h, fun h => key 9 (Or.inr rfl) h⟩

/-- **Mirror of `sec7_corner_big`.**  A face of size at least eight across the *incoming* boundary
edge forces a degree-three corner whose *outgoing* edge carries a face of size at most four. -/
private theorem sec7_corner_big_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hbig : 8 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {7, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r g.symm ≤ 4 := by
  classical
  have hb : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 8 :=
    inv_le_one_div_of_le _ 8 (by norm_num) hbig
  have ha3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  have ha : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h7] at h3
    refine ⟨h3, ?_⟩
    by_contra hge
    have hge5 : (5 : ℕ) ≤ faceSize r g.symm := by omega
    have ha5 : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
      inv_le_one_div_of_le _ 5 (by norm_num) hge5
    have hK := hpos g.fst
    rw [curv_triple r g.fst 7 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h7] at h4
    rw [curv_quad r g.fst 7 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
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
    rw [h7] at h5'
    rw [curv_quint r g.fst 7 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith

/-- **Mirror of `sec7_corner_type`.**  A corner whose incoming boundary edge carries a face of size
at least eight has face vector `{3, 7, b}` or `{4, 7, b}` with `b` that size, and in the second
case `b <= 9`. -/
private theorem sec7_corner_type_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hbig : 8 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 7, faceSize r p.symm}
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
          = {4, 7, faceSize r p.symm} ∧ faceSize r p.symm ≤ 9) := by
  obtain ⟨hvec, hle4⟩ := sec7_corner_big_prev r hrot hf hpos hdeg3 p g hpg h7 hbig
  have h3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  interval_cases hq : (faceSize r g.symm)
  · exact Or.inl (by rw [hvec, triple_swap])
  · refine Or.inr ⟨by rw [hvec, triple_swap], ?_⟩
    by_contra hge
    have hge10 : (10 : ℕ) ≤ faceSize r p.symm := by omega
    have hbq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 10 :=
      inv_le_one_div_of_le _ 10 (by norm_num) hge10
    have hK := hpos g.fst
    rw [curv_triple r g.fst 7 4 (faceSize r p.symm) hvec] at hK
    norm_num at hK
    linarith

/-- **The slot lemma, outgoing form.**  An `A`-corner (`{4,7,a}`, `8 <= a`) whose counted face lies
across its *outgoing* boundary edge has a square across the incoming one.  This is the paper's slot
step of `archive/section-7-A4-gap.md` section 3. -/
private theorem sec7_corner_A_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (hbig : 8 ≤ faceSize r g.symm)
    (hA : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {4, 7, faceSize r g.symm}) : faceSize r p.symm = 4 := by
  obtain ⟨hvec, _⟩ := sec7_corner_big r hrot hf hpos hdeg3 p g hpg h7 hbig
  have h4mem : (4 : ℕ) ∈ ({7, faceSize r g.symm, faceSize r p.symm} : Multiset ℕ) := by
    rw [← hvec, hA]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
  omega

/-- **The slot lemma, incoming form.**  Mirror of `sec7_corner_A_prev`. -/
private theorem sec7_corner_A_next (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (hbig : 8 ≤ faceSize r p.symm)
    (hA : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {4, 7, faceSize r p.symm}) : faceSize r g.symm = 4 := by
  obtain ⟨hvec, _⟩ := sec7_corner_big_prev r hrot hf hpos hdeg3 p g hpg h7 hbig
  have h4mem : (4 : ℕ) ∈ ({7, faceSize r g.symm, faceSize r p.symm} : Multiset ℕ) := by
    rw [← hvec, hA]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
  omega

/-- **A corner with a square across both of its boundary edges has face vector `{4,4,7}`.**  A
`{4,4}` pair is a sub-multiset of none of the three degree-four rows `{3,3,3,7}`, `{3,3,4,7}`,
`{3,3,5,7}` -- concretely, degree four would need `1/x > 1/2 - 1/7 - 1/2 < 0` for the fourth face,
which is impossible since `1/4 + 1/4 + 1/7 - 1 < 0` already. -/
private theorem sec7_corner_two_squares (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7)
    (hout : faceSize r g.symm = 4) (hin : faceSize r p.symm = 4) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m) :
    m = {4, 4, 7} := by
  classical
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h7, hout, hin] at h3
    have hmm : m = ({7, 4, 4} : Multiset ℕ) := by rw [← hm]; exact h3
    rw [hmm]; decide
  · exfalso
    rw [h7, hout, hin] at h4
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [curv_quad r g.fst 7 4 x 4 h4] at hK
    norm_num at hK
    linarith
  · exfalso
    rw [h7, hout, hin] at h5'
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [curv_quint r g.fst 7 4 x y 4 h5'] at hK
    norm_num at hK
    linarith

/-- **A non-zero sum puts a positive value on one of the seven corners**, hence (contraposing the
support row of the shipped statement) on a corner whose face vector has a `4`, an `8` or a `9`. -/
private theorem sec7_exists_pos (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h7 : faceSize r d = 7)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0)
    (hne : (∑ᶠ v, F v) ≠ 0) :
    ∃ i, i < 7 ∧ 0 < F ((faceSuccessor r)^[i] d).fst := by
  by_contra hc
  refine hne ?_
  rw [sec7_sum_localise r hrot hf hpos hdeg3 d h7 F hz]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hnp : ¬ (0 < F ((faceSuccessor r)^[i] d).fst) :=
    fun h => hc ⟨i, Finset.mem_range.1 hi, h⟩
  exact le_antisymm (not_lt.1 hnp) (hnn _)

/-! #### Section 7, layer 5: the corner verdicts used by the case analysis

`archive/section-7-count-design.md` section 3.  Each of these packages one line of the case
analysis: 'this corner cannot be the negative row', 'this corner is worth at least `c7`', and so
on, with the boundary-edge sizes as the only input. -/

/-- **The incoming boundary face is an entry of the corner's face vector.**  The companion of
`sec7_edge_face_mem`, which does the outgoing edge. -/
private theorem sec7_edge_face_mem_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : faceSize r p.symm ∈ m := by
  refine faceSize_mem_vector r g.fst m hm p.symm ?_
  rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot p, hpg]

/-- **A corner with a triangle across one of its boundary edges is not the negative row.**  The
`{4,7,9}` vector has three entries, so `sec7_corner_mem_edge` would have to put both the `4` and
the `9` across the *other* boundary edge.  This is what makes case II a of the design work: a
`{3,7,a}` corner hands its `3` to a neighbour, and that neighbour is then non-negative. -/
private theorem sec7_corner_three_not479 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (h3 : faceSize r g.symm = 3 ∨ faceSize r p.symm = 3) : m ≠ {4, 7, 9} := by
  intro hrow
  have hcard : m.card = 3 := by rw [hrow]; rfl
  have h4 : (4 : ℕ) ∈ m := by rw [hrow]; decide
  have h9 : (9 : ℕ) ∈ m := by rw [hrow]; decide
  rcases sec7_corner_mem_edge r hrot p g hpg h7 m hm hcard 4 h4 (by norm_num) with ha | ha <;>
    rcases sec7_corner_mem_edge r hrot p g hpg h7 m hm hcard 9 h9 (by norm_num) with hb | hb <;>
      omega

/-- **A `B` corner hands a triangle to one of its two neighbours.**  `{3,7,a}` has three entries,
so the `3` sits across one of the two boundary edges. -/
private theorem sec7_corner_B_three (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hrow : m = {3, 7, 8} ∨ m = {3, 7, 9}) :
    faceSize r g.symm = 3 ∨ faceSize r p.symm = 3 := by
  have hcard : m.card = 3 := by rcases hrow with h | h <;> rw [h] <;> rfl
  have h3 : (3 : ℕ) ∈ m := by rcases hrow with h | h <;> rw [h] <;> decide
  exact sec7_corner_mem_edge r hrot p g hpg h7 m hm hcard 3 h3 (by norm_num)

/-- **A corner with two small boundary edges has non-negative charge.**  Both of its boundary faces
have size at most seven, so `sec7_corner_no_big` keeps `8` and `9` out of its face vector; in
particular it is not the negative row `{4,7,9}`. -/
private theorem sec7_corner_small_nonneg (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : faceSize r g.symm ≤ 7) (hin : faceSize r p.symm ≤ 7) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → 8 ∉ m → 9 ∉ m → q = 0) :
    0 ≤ (curvature r g.fst - 2 / 209) * q := by
  obtain ⟨h8, h9⟩ := sec7_corner_no_big r hrot hf hpos hdeg3 p g hpg h7 m hm hout hin
  refine sec7_c_nonneg r hf hpos hdeg3 g.fst m hm (sec7_seven_mem r g h7 m hm) q hq0 hsupp ?_
  intro hrow
  exact h9 (by rw [hrow]; decide)

/-- **A corner with two small boundary edges, one of them a square, is worth at least
`c7 = 153/11704 = 0.0130725`.**  This is the workhorse of case II b: the two corners next to an
anchored `9`-edge each have a square across their outer boundary edge. -/
private theorem sec7_corner_small_four (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : faceSize r g.symm ≤ 7) (hin : faceSize r p.symm ≤ 7)
    (h4 : faceSize r g.symm = 4 ∨ faceSize r p.symm = 4) (q : ℚ)
    (h3347 : m = {3, 3, 4, 7} → 1 / 2 ≤ q)
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q) :
    (153 / 11704 : ℚ) ≤ (curvature r g.fst - 2 / 209) * q := by
  obtain ⟨h8m, h9m⟩ := sec7_corner_no_big r hrot hf hpos hdeg3 p g hpg h7 m hm hout hin
  have h4m : (4 : ℕ) ∈ m := by
    rcases h4 with h | h
    · have := sec7_edge_face_mem r hrot g m hm
      rwa [h] at this
    · have := sec7_edge_face_mem_prev r hrot p g hpg m hm
      rwa [h] at this
  exact sec7_c_four r hf hpos hdeg3 g.fst m hm (sec7_seven_mem r g h7 m hm) h4m h8m h9m q h3347
    hhalf

/-- **The same corner, once `{4,7,7}` is ruled out, is worth at least
`877/35112 = 0.0249772`.**  Case II b applies this after `sec7_no_three_sevens` has shown that the
two square corners of a pattern cannot both be `{4,7,7}`. -/
private theorem sec7_corner_small_four_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : faceSize r g.symm ≤ 7) (hin : faceSize r p.symm ≤ 7)
    (h4 : faceSize r g.symm = 4 ∨ faceSize r p.symm = 4) (hne : m ≠ {4, 7, 7}) (q : ℚ)
    (h3347 : m = {3, 3, 4, 7} → 1 / 2 ≤ q)
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q) :
    (877 / 35112 : ℚ) ≤ (curvature r g.fst - 2 / 209) * q := by
  obtain ⟨h8m, h9m⟩ := sec7_corner_no_big r hrot hf hpos hdeg3 p g hpg h7 m hm hout hin
  have h4m : (4 : ℕ) ∈ m := by
    rcases h4 with h | h
    · have := sec7_edge_face_mem r hrot g m hm
      rwa [h] at this
    · have := sec7_edge_face_mem_prev r hrot p g hpg m hm
      rwa [h] at this
  exact sec7_c_four_big r hf hpos hdeg3 g.fst m hm (sec7_seven_mem r g h7 m hm) h4m h8m h9m hne q
    h3347 hhalf

/-- **A corner of a `{4,7,7}` face vector has a 7-face across its other boundary edge.**  Used
with `sec7_no_three_sevens` in case II b: if both square corners of a pattern were `{4,7,7}`, the
7-faces they see across their inner edges would meet at the corner between them.  Both boundary
faces are entries of the vector, hence `4` or `7`; they cannot both be `4`, since
`sec7_corner_two_squares` would make the vector `{4,4,7}`. -/
private theorem sec7_corner_477_seven (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hrow : m = {4, 7, 7}) (h4 : faceSize r g.symm = 4 ∨ faceSize r p.symm = 4) :
    (faceSize r g.symm = 4 ∧ faceSize r p.symm = 7) ∨
      (faceSize r p.symm = 4 ∧ faceSize r g.symm = 7) := by
  have hmemo : faceSize r g.symm ∈ ({4, 7, 7} : Multiset ℕ) := by
    rw [← hrow]; exact sec7_edge_face_mem r hrot g m hm
  have hmemi : faceSize r p.symm ∈ ({4, 7, 7} : Multiset ℕ) := by
    rw [← hrow]; exact sec7_edge_face_mem_prev r hrot p g hpg m hm
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmemo hmemi
  have hnot44 : ¬ (faceSize r g.symm = 4 ∧ faceSize r p.symm = 4) := by
    rintro ⟨ho, hi⟩
    have := sec7_corner_two_squares r hrot hf hpos hdeg3 p g hpg h7 ho hi m hm
    rw [hrow] at this
    exact absurd this (by decide)
  rcases h4 with h | h
  · refine Or.inl ⟨h, ?_⟩
    have : faceSize r p.symm ≠ 4 := fun hc => hnot44 ⟨h, hc⟩
    omega
  · refine Or.inr ⟨h, ?_⟩
    have : faceSize r g.symm ≠ 4 := fun hc => hnot44 ⟨hc, h⟩
    omega

/-- **A corner carrying positive `phi`, once the three `B`/negative rows are excluded, is worth at
least `c7 = 153/11704` unless its face vector is `{4,7,8}`.**  This is case I of the design: the
seven rows that remain all contain a `4`, and `{4,7,7}` attains `c7`; only `{4,7,8}` falls below the
target, and it is handled by pairing the two endpoints of its `8`-edge. -/
private theorem sec7_corner_pos_row (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h7 : 7 ∈ m) (q : ℚ) (hqpos : 0 < q)
    (hsupp : 4 ∉ m → 8 ∉ m → 9 ∉ m → q = 0)
    (h3347 : m = {3, 3, 4, 7} → 1 / 2 ≤ q)
    (hhalf : m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
      m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ q)
    (hn479 : m ≠ {4, 7, 9}) (hnB8 : m ≠ {3, 7, 8}) (hnB9 : m ≠ {3, 7, 9}) :
    (153 / 11704 : ℚ) ≤ (curvature r v - 2 / 209) * q ∨ m = {4, 7, 8} := by
  classical
  have hsp : 4 ∈ m ∨ 8 ∈ m ∨ 9 ∈ m := by
    by_contra hc
    simp only [not_or] at hc
    rw [hsupp hc.1 hc.2.1 hc.2.2] at hqpos
    exact absurd hqpos (lt_irrefl 0)
  rcases sec7_vertex_classify r hf hpos hdeg3 v m hm h7 hsp with
    h | h | h | h | h | h | h | h | h | h
  · refine Or.inl ?_
    have hq2 : (1 : ℚ) / 2 ≤ q := hhalf (Or.inl h)
    rw [sec7_cv_347 r v m hm h]; linarith
  · refine Or.inl ?_
    have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 1 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_447 r v m hm h]; linarith
  · refine Or.inl ?_
    have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 2 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_457 r v m hm h]; linarith
  · refine Or.inl ?_
    have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 3 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_467 r v m hm h]; linarith
  · refine Or.inl ?_
    have hq2 : (1 : ℚ) / 2 ≤ q := by
      refine hhalf ?_
      iterate 4 refine Or.inr ?_
      exact Or.inl h
    rw [sec7_cv_477 r v m hm h]; linarith
  · exact Or.inr h
  · exact absurd h hn479
  · exact absurd h hnB8
  · exact absurd h hnB9
  · refine Or.inl ?_
    have hq2 : (1 : ℚ) / 2 ≤ q := h3347 h
    rw [sec7_cv_3347 r v m hm h]; linarith

/-- **The two sides of a big boundary edge.**  Let the boundary edge of `g` carry a face of size at
least eight and let neither of its two endpoints be one of the paper's `B` rows `{3,7,8}`, `{3,7,9}`.
Then either the edge is *counted* (size at most 9) and both endpoints have a square across their
other boundary edge, or it is *dead* (size at least 10) and both have a triangle there.  This is the
uniform form of `archive/section-7-count-design.md` section 3's case II b bookkeeping: the pattern
analysis uses nothing about a big edge except this dichotomy. -/
private theorem sec7_big_edge_sides (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g q : G.Dart)
    (hpg : faceSuccessor r p = g) (hgq : faceSuccessor r g = q) (h7 : faceSize r g = 7)
    (hbig : 8 ≤ faceSize r g.symm)
    (hB : ∀ w : Fin n, w = g.fst ∨ w = q.fst →
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = w)).val ≠ {3, 7, 8} ∧
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = w)).val
        ≠ {3, 7, 9}) :
    (faceSize r g.symm ≤ 9 ∧ faceSize r p.symm = 4 ∧ faceSize r q.symm = 4) ∨
      (10 ≤ faceSize r g.symm ∧ faceSize r p.symm = 3 ∧ faceSize r q.symm = 3) := by
  have h7q : faceSize r q = 7 := by rw [faceSize_succ_eq r g q hgq]; exact h7
  rcases sec7_corner_type r hrot hf hpos hdeg3 p g hpg h7 hbig with hg3 | ⟨hg4, hle9⟩
  · -- the near endpoint is of type `{3, 7, a}`, so the edge is dead
    have hs10 : 10 ≤ faceSize r g.symm := by
      by_contra hc
      have h89 : faceSize r g.symm = 8 ∨ faceSize r g.symm = 9 := by omega
      rcases h89 with h | h
      · exact (hB g.fst (Or.inl rfl)).1 (by rw [hg3, h])
      · exact (hB g.fst (Or.inl rfl)).2 (by rw [hg3, h])
    refine Or.inr ⟨hs10, ?_, ?_⟩
    · have hmem : (3 : ℕ) ∈ ({3, 7, faceSize r g.symm} : Multiset ℕ) := by simp
      rcases sec7_corner_mem_edge r hrot p g hpg h7 _ hg3 (by rfl) 3 hmem (by norm_num) with h | h
      · omega
      · exact h
    · have hq3 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = q.fst)).val
          = {3, 7, faceSize r g.symm} := by
        rcases sec7_corner_type_prev r hrot hf hpos hdeg3 g q hgq h7q hbig with h | ⟨-, hle⟩
        · exact h
        · omega
      have hmem : (3 : ℕ) ∈ ({3, 7, faceSize r g.symm} : Multiset ℕ) := by simp
      rcases sec7_corner_mem_edge r hrot g q hgq h7q _ hq3 (by rfl) 3 hmem (by norm_num) with h | h
      · exact h
      · omega
  · -- the near endpoint is of type `{4, 7, a}`, so the edge is counted
    refine Or.inl ⟨hle9, sec7_corner_A_prev r hrot hf hpos hdeg3 p g hpg h7 hbig hg4, ?_⟩
    rcases sec7_corner_type_prev r hrot hf hpos hdeg3 g q hgq h7q hbig with hq3 | ⟨hq4, -⟩
    · exfalso
      have h89 : faceSize r g.symm = 8 ∨ faceSize r g.symm = 9 := by omega
      rcases h89 with h | h
      · exact (hB q.fst (Or.inr rfl)).1 (by rw [hq3, h])
      · exact (hB q.fst (Or.inr rfl)).2 (by rw [hq3, h])
    · exact sec7_corner_A_next r hrot hf hpos hdeg3 g q hgq h7q hbig hq4

/-- **Two square corners one apart are not both `{4,7,7}`.**  If the corner `b.fst` has a square
across its incoming edge `a` and the corner `d.fst` a square across its outgoing edge `d`, and both
had face vector `{4,7,7}`, then `b.symm` and `c.symm` would both have size 7 and the corner between
them would see a 7-face across both of its boundary edges, which `sec7_no_three_sevens` forbids. -/
private theorem sec7_two_squares_split (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (a b c d : G.Dart)
    (hab : faceSuccessor r a = b) (hbc : faceSuccessor r b = c) (hcd : faceSuccessor r c = d)
    (h7 : faceSize r b = 7) (ha4 : faceSize r a.symm = 4) (hd4 : faceSize r d.symm = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = b.fst)).val
        ≠ {4, 7, 7} ∨
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = d.fst)).val
        ≠ {4, 7, 7} := by
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨hb477, hd477⟩ := hc
  have h7c : faceSize r c = 7 := by rw [faceSize_succ_eq r b c hbc]; exact h7
  have h7d : faceSize r d = 7 := by rw [faceSize_succ_eq r c d hcd]; exact h7c
  have hb7 : faceSize r b.symm = 7 := by
    rcases sec7_corner_477_seven r hrot hf hpos hdeg3 a b hab h7 _ rfl hb477 (Or.inr ha4) with
      ⟨-, h⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hc7 : faceSize r c.symm = 7 := by
    rcases sec7_corner_477_seven r hrot hf hpos hdeg3 c d hcd h7d _ rfl hd477 (Or.inl hd4) with
      ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  exact sec7_no_three_sevens r hrot hf hpos hdeg3 b c hbc h7c hc7 hb7

/-- **Case II b of section 7: one counted boundary edge suffices.**  Given a heptagon
`g0, ..., g6` of `sigma`, no corner of `sigma` on one of the paper's `B` rows `{3,7,8}`, `{3,7,9}`,
and a *counted* face (size 8 or 9) across the boundary edge of `g0`, the seven charges already add
up to at least `0.0095`.

Proof (`archive/section-7-count-design.md` section 3, case II b).  By `sec7_big_edge_sides` the
anchor edge puts a square across the boundary edges of `g6` and `g1`.  The remaining big edges lie
among `2, 3, 4, 5` and are pairwise non-adjacent (`sec7_no_two_big`), which leaves the eight
patterns of the design.  In each of them the squares propagated by `sec7_big_edge_sides` either put
a corner on `{4,4,7}` (`195/2926`), or leave two corners with one square each, of which
`sec7_two_squares_split` upgrades one to `877/35112`; the universal bound `c1 = -295/52668` of
`sec7_c_lower` covers the endpoints of the big edges, and corners with two small boundary edges are
non-negative.  The tightest pattern is a single extra counted edge next to the anchor
(`4 c1 + c7 + 877/35112 = 0.0156`). -/
private theorem sec7_edge0 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (g0 g1 g2 g3 g4 g5 g6 : G.Dart)
    (hs0 : faceSuccessor r g0 = g1) (hs1 : faceSuccessor r g1 = g2)
    (hs2 : faceSuccessor r g2 = g3) (hs3 : faceSuccessor r g3 = g4)
    (hs4 : faceSuccessor r g4 = g5) (hs5 : faceSuccessor r g5 = g6)
    (hs6 : faceSuccessor r g6 = g0) (h7 : faceSize r g0 = 7)
    (hsig : Quot.mk (faceSuccessor r).SameCycle g0 = σ)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → 8 ∉ m → 9 ∉ m → F v = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → F v = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 2 ≤ F v) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ F v))
    (hnoB : ∀ v, (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          ≠ {3, 7, 8} ∧
        Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          ≠ {3, 7, 9})
    (hb0 : 8 ≤ faceSize r g0.symm) (hb0' : faceSize r g0.symm ≤ 9) :
    (0.0095 : ℚ) ≤ (curvature r g0.fst - 2 / 209) * F g0.fst
      + (curvature r g1.fst - 2 / 209) * F g1.fst
      + (curvature r g2.fst - 2 / 209) * F g2.fst
      + (curvature r g3.fst - 2 / 209) * F g3.fst
      + (curvature r g4.fst - 2 / 209) * F g4.fst
      + (curvature r g5.fst - 2 / 209) * F g5.fst
      + (curvature r g6.fst - 2 / 209) * F g6.fst := by
  have hnum : (0.0095 : ℚ) = 19 / 2000 := by norm_num
  rw [hnum]
  -- the walk data
  have h71 : faceSize r g1 = 7 := by rw [faceSize_succ_eq r g0 g1 hs0]; exact h7
  have h72 : faceSize r g2 = 7 := by rw [faceSize_succ_eq r g1 g2 hs1]; exact h71
  have h73 : faceSize r g3 = 7 := by rw [faceSize_succ_eq r g2 g3 hs2]; exact h72
  have h74 : faceSize r g4 = 7 := by rw [faceSize_succ_eq r g3 g4 hs3]; exact h73
  have h75 : faceSize r g5 = 7 := by rw [faceSize_succ_eq r g4 g5 hs4]; exact h74
  have h76 : faceSize r g6 = 7 := by rw [faceSize_succ_eq r g5 g6 hs5]; exact h75
  have hq1 : Quot.mk (faceSuccessor r).SameCycle g1 = σ := by
    rw [← hsig]; exact quot_of_succ r g0 g1 hs0
  have hq2 : Quot.mk (faceSuccessor r).SameCycle g2 = σ := by
    rw [← hq1]; exact quot_of_succ r g1 g2 hs1
  have hq3 : Quot.mk (faceSuccessor r).SameCycle g3 = σ := by
    rw [← hq2]; exact quot_of_succ r g2 g3 hs2
  have hq4 : Quot.mk (faceSuccessor r).SameCycle g4 = σ := by
    rw [← hq3]; exact quot_of_succ r g3 g4 hs3
  have hq5 : Quot.mk (faceSuccessor r).SameCycle g5 = σ := by
    rw [← hq4]; exact quot_of_succ r g4 g5 hs4
  have hq6 : Quot.mk (faceSuccessor r).SameCycle g6 = σ := by
    rw [← hq5]; exact quot_of_succ r g5 g6 hs5
  obtain ⟨hsupp0, hone0, h33470, hhalf0⟩ := hspec g0.fst _ rfl ⟨g0, rfl, hsig⟩
  obtain ⟨hsupp1, hone1, h33471, hhalf1⟩ := hspec g1.fst _ rfl ⟨g1, rfl, hq1⟩
  obtain ⟨hsupp2, hone2, h33472, hhalf2⟩ := hspec g2.fst _ rfl ⟨g2, rfl, hq2⟩
  obtain ⟨hsupp3, hone3, h33473, hhalf3⟩ := hspec g3.fst _ rfl ⟨g3, rfl, hq3⟩
  obtain ⟨hsupp4, hone4, h33474, hhalf4⟩ := hspec g4.fst _ rfl ⟨g4, rfl, hq4⟩
  obtain ⟨hsupp5, hone5, h33475, hhalf5⟩ := hspec g5.fst _ rfl ⟨g5, rfl, hq5⟩
  obtain ⟨hsupp6, hone6, h33476, hhalf6⟩ := hspec g6.fst _ rfl ⟨g6, rfl, hq6⟩
  have hlow0 := sec7_c_lower r hf hpos hdeg3 g0.fst _ rfl (sec7_seven_mem r g0 h7 _ rfl) _
    (hnn _) hsupp0 hone0
  have hlow1 := sec7_c_lower r hf hpos hdeg3 g1.fst _ rfl (sec7_seven_mem r g1 h71 _ rfl) _
    (hnn _) hsupp1 hone1
  have hlow2 := sec7_c_lower r hf hpos hdeg3 g2.fst _ rfl (sec7_seven_mem r g2 h72 _ rfl) _
    (hnn _) hsupp2 hone2
  have hlow3 := sec7_c_lower r hf hpos hdeg3 g3.fst _ rfl (sec7_seven_mem r g3 h73 _ rfl) _
    (hnn _) hsupp3 hone3
  have hlow4 := sec7_c_lower r hf hpos hdeg3 g4.fst _ rfl (sec7_seven_mem r g4 h74 _ rfl) _
    (hnn _) hsupp4 hone4
  have hlow5 := sec7_c_lower r hf hpos hdeg3 g5.fst _ rfl (sec7_seven_mem r g5 h75 _ rfl) _
    (hnn _) hsupp5 hone5
  have hlow6 := sec7_c_lower r hf hpos hdeg3 g6.fst _ rfl (sec7_seven_mem r g6 h76 _ rfl) _
    (hnn _) hsupp6 hone6
  -- the anchor edge is counted, so its two neighbouring boundary edges carry squares
  rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g6 g0 g1 hs6 hs0 h7 hb0
      (fun w hw => by
        rcases hw with rfl | rfl
        · exact hnoB _ ⟨g0, rfl, hsig⟩
        · exact hnoB _ ⟨g1, rfl, hq1⟩) with
    ⟨-, hsq6, hsq1⟩ | ⟨hdead0, -, -⟩
  swap
  · exact absurd hb0' (by omega)
  by_cases hbg2 : 8 ≤ faceSize r g2.symm
  · by_cases hbg3 : 8 ≤ faceSize r g3.symm
    · exact (sec7_no_two_big r hrot hf hpos hdeg3 g2 g3 hs2 h73 hbg3 hbg2).elim
    rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g1 g2 g3 hs1 hs2 h72 hbg2
        (fun w hw => by
          rcases hw with rfl | rfl
          · exact hnoB _ ⟨g2, rfl, hq2⟩
          · exact hnoB _ ⟨g3, rfl, hq3⟩) with
      ⟨-, -, hsq3⟩ | ⟨-, hbad, -⟩
    swap
    · exact absurd hsq1 (by omega)
    by_cases hbg4 : 8 ≤ faceSize r g4.symm
    · by_cases hbg5 : 8 ≤ faceSize r g5.symm
      · exact (sec7_no_two_big r hrot hf hpos hdeg3 g4 g5 hs4 h75 hbg5 hbg4).elim
      -- pattern {2, 4}: both extra edges are counted, and the corner `g6.fst` has two squares
      rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g3 g4 g5 hs3 hs4 h74 hbg4
          (fun w hw => by
            rcases hw with rfl | rfl
            · exact hnoB _ ⟨g4, rfl, hq4⟩
            · exact hnoB _ ⟨g5, rfl, hq5⟩) with
        ⟨-, -, hsq5⟩ | ⟨-, hbad, -⟩
      swap
      · exact absurd hsq3 (by omega)
      have hrow6 := sec7_corner_two_squares r hrot hf hpos hdeg3 g5 g6 hs5 h76 hsq6 hsq5 _ rfl
      have hz6 := sec7_c_two_squares r g6.fst _ rfl _ hrow6 hhalf6
      linarith
    by_cases hbg5 : 8 ≤ faceSize r g5.symm
    · -- pattern {2, 5}: the corner `g4.fst` has two squares
      rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g4 g5 g6 hs4 hs5 h75 hbg5
          (fun w hw => by
            rcases hw with rfl | rfl
            · exact hnoB _ ⟨g5, rfl, hq5⟩
            · exact hnoB _ ⟨g6, rfl, hq6⟩) with
        ⟨-, hsq4, -⟩ | ⟨-, -, hbad⟩
      swap
      · exact absurd hsq6 (by omega)
      have hrow4 := sec7_corner_two_squares r hrot hf hpos hdeg3 g3 g4 hs3 h74 hsq4 hsq3 _ rfl
      have hz4 := sec7_c_two_squares r g4.fst _ rfl _ hrow4 hhalf4
      linarith
    · -- pattern {2}: the tightest case; `g4.fst` and `g6.fst` each have one square
      rcases sec7_two_squares_split r hrot hf hpos hdeg3 g3 g4 g5 g6 hs3 hs4 hs5 h74 hsq3 hsq6 with
        hne4 | hne6
      · have hz4 := sec7_corner_small_four_big r hrot hf hpos hdeg3 g3 g4 hs3 h74 _ rfl
          (by omega) (by omega) (Or.inr hsq3) hne4 _ h33474 hhalf4
        have hz6 := sec7_corner_small_four r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl
          (by omega) (by omega) (Or.inl hsq6) _ h33476 hhalf6
        have hz5 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g4 g5 hs4 h75 _ rfl
          (by omega) (by omega) _ (hnn _) hsupp5
        linarith
      · have hz4 := sec7_corner_small_four r hrot hf hpos hdeg3 g3 g4 hs3 h74 _ rfl
          (by omega) (by omega) (Or.inr hsq3) _ h33474 hhalf4
        have hz6 := sec7_corner_small_four_big r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl
          (by omega) (by omega) (Or.inl hsq6) hne6 _ h33476 hhalf6
        have hz5 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g4 g5 hs4 h75 _ rfl
          (by omega) (by omega) _ (hnn _) hsupp5
        linarith
  by_cases hbg3 : 8 ≤ faceSize r g3.symm
  · by_cases hbg4 : 8 ≤ faceSize r g4.symm
    · exact (sec7_no_two_big r hrot hf hpos hdeg3 g3 g4 hs3 h74 hbg4 hbg3).elim
    rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g2 g3 g4 hs2 hs3 h73 hbg3
        (fun w hw => by
          rcases hw with rfl | rfl
          · exact hnoB _ ⟨g3, rfl, hq3⟩
          · exact hnoB _ ⟨g4, rfl, hq4⟩) with
      ⟨-, hsq2, hsq4⟩ | ⟨hdead3, h3e2, h3e4⟩
    · -- edge 3 is counted
      by_cases hbg5 : 8 ≤ faceSize r g5.symm
      · -- pattern {3, 5}: the corner `g2.fst` has two squares
        have hrow2 := sec7_corner_two_squares r hrot hf hpos hdeg3 g1 g2 hs1 h72 hsq2 hsq1 _ rfl
        have hz2 := sec7_c_two_squares r g2.fst _ rfl _ hrow2 hhalf2
        linarith
      · -- pattern {3}: the corner `g2.fst` has two squares as well
        have hrow2 := sec7_corner_two_squares r hrot hf hpos hdeg3 g1 g2 hs1 h72 hsq2 hsq1 _ rfl
        have hz2 := sec7_c_two_squares r g2.fst _ rfl _ hrow2 hhalf2
        have hz5 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g4 g5 hs4 h75 _ rfl
          (by omega) (by omega) _ (hnn _) hsupp5
        have hz6 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl
          (by omega) (by omega) _ (hnn _) hsupp6
        linarith
    · -- edge 3 is dead: the corners `g3.fst`, `g4.fst` contribute nothing and `g2.fst` has a
      -- square and a triangle, so it is not `{4,7,7}`.  Edge 5 cannot be big here: a big edge 5
      -- would put either a square (counted) or a triangle (dead) across the boundary edge of
      -- `g4`, against the dead edge 3's triangle there resp. against the anchor's square at `g6`.
      have hs5le : faceSize r g5.symm ≤ 7 := by
        by_contra hc
        rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g4 g5 g6 hs4 hs5 h75 (by omega)
            (fun w hw => by
              rcases hw with rfl | rfl
              · exact hnoB _ ⟨g5, rfl, hq5⟩
              · exact hnoB _ ⟨g6, rfl, hq6⟩) with
          ⟨-, hfour, -⟩ | ⟨-, -, hthree⟩
        · omega
        · omega
      have hz3 := sec7_c_nonneg r hf hpos hdeg3 g3.fst _ rfl (sec7_seven_mem r g3 h73 _ rfl) _
        (hnn _) hsupp3 (sec7_corner_three_not479 r hrot g2 g3 hs2 h73 _ rfl (Or.inr h3e2))
      have hz4 := sec7_c_nonneg r hf hpos hdeg3 g4.fst _ rfl (sec7_seven_mem r g4 h74 _ rfl) _
        (hnn _) hsupp4 (sec7_corner_three_not479 r hrot g3 g4 hs3 h74 _ rfl (Or.inl h3e4))
      have hne2 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val ≠ {4, 7, 7} := by
        intro hrow
        rcases sec7_corner_477_seven r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl hrow
            (Or.inr hsq1) with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · omega
      have hz2 := sec7_corner_small_four_big r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl
        (by omega) (by omega) (Or.inr hsq1) hne2 _ h33472 hhalf2
      have hz5 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g4 g5 hs4 h75 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp5
      have hz6 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp6
      linarith
  by_cases hbg4 : 8 ≤ faceSize r g4.symm
  · by_cases hbg5 : 8 ≤ faceSize r g5.symm
    · exact (sec7_no_two_big r hrot hf hpos hdeg3 g4 g5 hs4 h75 hbg5 hbg4).elim
    rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g3 g4 g5 hs3 hs4 h74 hbg4
        (fun w hw => by
          rcases hw with rfl | rfl
          · exact hnoB _ ⟨g4, rfl, hq4⟩
          · exact hnoB _ ⟨g5, rfl, hq5⟩) with
      ⟨-, hsq3, hsq5⟩ | ⟨hdead4, h3e3, h3e5⟩
    · -- pattern {4}, counted: the corner `g6.fst` has two squares
      have hrow6 := sec7_corner_two_squares r hrot hf hpos hdeg3 g5 g6 hs5 h76 hsq6 hsq5 _ rfl
      have hz6 := sec7_c_two_squares r g6.fst _ rfl _ hrow6 hhalf6
      have hz2 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp2
      have hz3 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g2 g3 hs2 h73 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp3
      linarith
    · -- pattern {4}, dead
      have hz4 := sec7_c_nonneg r hf hpos hdeg3 g4.fst _ rfl (sec7_seven_mem r g4 h74 _ rfl) _
        (hnn _) hsupp4 (sec7_corner_three_not479 r hrot g3 g4 hs3 h74 _ rfl (Or.inr h3e3))
      have hz5 := sec7_c_nonneg r hf hpos hdeg3 g5.fst _ rfl (sec7_seven_mem r g5 h75 _ rfl) _
        (hnn _) hsupp5 (sec7_corner_three_not479 r hrot g4 g5 hs4 h75 _ rfl (Or.inl h3e5))
      have hne6 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g6.fst)).val ≠ {4, 7, 7} := by
        intro hrow
        rcases sec7_corner_477_seven r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl hrow
            (Or.inl hsq6) with ⟨-, h⟩ | ⟨h, -⟩
        · omega
        · omega
      have hz6 := sec7_corner_small_four_big r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl
        (by omega) (by omega) (Or.inl hsq6) hne6 _ h33476 hhalf6
      have hz2 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp2
      have hz3 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g2 g3 hs2 h73 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp3
      linarith
  by_cases hbg5 : 8 ≤ faceSize r g5.symm
  · -- pattern {5}: the mirror of pattern {2}
    rcases sec7_big_edge_sides r hrot hf hpos hdeg3 g4 g5 g6 hs4 hs5 h75 hbg5
        (fun w hw => by
          rcases hw with rfl | rfl
          · exact hnoB _ ⟨g5, rfl, hq5⟩
          · exact hnoB _ ⟨g6, rfl, hq6⟩) with
      ⟨-, hsq4, -⟩ | ⟨-, -, hbad⟩
    swap
    · exact absurd hsq6 (by omega)
    rcases sec7_two_squares_split r hrot hf hpos hdeg3 g1 g2 g3 g4 hs1 hs2 hs3 h72 hsq1 hsq4 with
      hne2 | hne4
    · have hz2 := sec7_corner_small_four_big r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl
        (by omega) (by omega) (Or.inr hsq1) hne2 _ h33472 hhalf2
      have hz4 := sec7_corner_small_four r hrot hf hpos hdeg3 g3 g4 hs3 h74 _ rfl
        (by omega) (by omega) (Or.inl hsq4) _ h33474 hhalf4
      have hz3 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g2 g3 hs2 h73 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp3
      linarith
    · have hz2 := sec7_corner_small_four r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl
        (by omega) (by omega) (Or.inr hsq1) _ h33472 hhalf2
      have hz4 := sec7_corner_small_four_big r hrot hf hpos hdeg3 g3 g4 hs3 h74 _ rfl
        (by omega) (by omega) (Or.inl hsq4) hne4 _ h33474 hhalf4
      have hz3 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g2 g3 hs2 h73 _ rfl
        (by omega) (by omega) _ (hnn _) hsupp3
      linarith
  · -- pattern {}: the anchor is the only big edge
    have hz2 := sec7_corner_small_four r hrot hf hpos hdeg3 g1 g2 hs1 h72 _ rfl
      (by omega) (by omega) (Or.inr hsq1) _ h33472 hhalf2
    have hz6 := sec7_corner_small_four r hrot hf hpos hdeg3 g5 g6 hs5 h76 _ rfl
      (by omega) (by omega) (Or.inl hsq6) _ h33476 hhalf6
    have hz3 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g2 g3 hs2 h73 _ rfl
      (by omega) (by omega) _ (hnn _) hsupp3
    have hz4 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g3 g4 hs3 h74 _ rfl
      (by omega) (by omega) _ (hnn _) hsupp4
    have hz5 := sec7_corner_small_nonneg r hrot hf hpos hdeg3 g4 g5 hs4 h75 _ rfl
      (by omega) (by omega) _ (hnn _) hsupp5
    linarith
/-! #### Section 7, layer 6: the remaining two cases and the whole count

`archive/section-7-count-design.md` section 3.  Case II b is `sec7_edge0`; what is left is case II a
(a `B` corner, the tightest case of the whole proof) and the case where no boundary edge is counted
at all, which subsumes the design's case I. -/

/-- **A corner neither of whose boundary edges is counted carries no `8` and no `9`.**  Variant of
`sec7_corner_no_big` which allows a *dead* boundary edge (size at least ten): the four rows of
table 7.1 with an `8` or a `9` all have three entries, so `sec7_corner_mem_edge` would put that
entry across one of the two boundary edges, making that edge counted. -/
private theorem sec7_corner_uncounted (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h7 : faceSize r g = 7) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : ¬ (8 ≤ faceSize r g.symm ∧ faceSize r g.symm ≤ 9))
    (hin : ¬ (8 ≤ faceSize r p.symm ∧ faceSize r p.symm ≤ 9)) : 8 ∉ m ∧ 9 ∉ m := by
  classical
  have key : ∀ a : ℕ, (a = 8 ∨ a = 9) → a ∈ m → False := by
    intro a ha ham
    have hsp : 4 ∈ m ∨ 8 ∈ m ∨ 9 ∈ m := by
      rcases ha with rfl | rfl
      · exact Or.inr (Or.inl ham)
      · exact Or.inr (Or.inr ham)
    have ha8 : 8 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    have ha9 : a ≤ 9 := by rcases ha with rfl | rfl <;> norm_num
    have hcard : m.card = 3 := by
      rcases sec7_vertex_classify r hf hpos hdeg3 g.fst m hm
        (sec7_seven_mem r g h7 m hm) hsp with
        h | h | h | h | h | h | h | h | h | h
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; rfl
      · exfalso
        rw [h] at ham
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ham
        omega
    rcases sec7_corner_mem_edge r hrot p g hpg h7 m hm hcard a ham (by omega) with h | h
    · omega
    · omega
  exact ⟨fun h => key 8 (Or.inl rfl) h, fun h => key 9 (Or.inr rfl) h⟩

/-- **Case II a of the design: a `B` corner together with its non-negative neighbour.**  A corner
`b.fst` of type `{3,7,8}` or `{3,7,9}` contributes at least `cB = 2047/52668`, and the neighbour
across its triangle -- `a.fst` when the triangle is across the incoming boundary edge, `c.fst` when
it is across the outgoing one -- is not the negative row `{4,7,9}` and so contributes at least `0`.
With the universal `c1` of `sec7_c_lower` on the other five corners this gives
`cB + 5 c1 = 143/13167 = 0.0108606`, the tightest case of the whole estimate. -/
private theorem sec7_B_corner (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (z a b c : G.Dart)
    (hza : faceSuccessor r z = a) (hab : faceSuccessor r a = b) (hbc : faceSuccessor r b = c)
    (h7 : faceSize r b = 7) (hsig : Quot.mk (faceSuccessor r).SameCycle b = σ)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → 8 ∉ m → 9 ∉ m → F v = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → F v = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 2 ≤ F v) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ F v))
    (hrow : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = b.fst)).val = {3, 7, 8} ∨
        Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = b.fst)).val = {3, 7, 9}) :
    (2047 / 52668 : ℚ) ≤ (curvature r b.fst - 2 / 209) * F b.fst ∧
      (0 ≤ (curvature r a.fst - 2 / 209) * F a.fst ∨
        0 ≤ (curvature r c.fst - 2 / 209) * F c.fst) := by
  have h7a : faceSize r a = 7 := by rw [← faceSize_succ_eq r a b hab]; exact h7
  have h7c : faceSize r c = 7 := by rw [faceSize_succ_eq r b c hbc]; exact h7
  have hqa : Quot.mk (faceSuccessor r).SameCycle a = σ :=
    (quot_of_succ r a b hab).symm.trans hsig
  have hqc : Quot.mk (faceSuccessor r).SameCycle c = σ := (quot_of_succ r b c hbc).trans hsig
  obtain ⟨-, -, -, hhalfb⟩ := hspec b.fst _ rfl ⟨b, rfl, hsig⟩
  obtain ⟨hsuppa, -, -, -⟩ := hspec a.fst _ rfl ⟨a, rfl, hqa⟩
  obtain ⟨hsuppc, -, -, -⟩ := hspec c.fst _ rfl ⟨c, rfl, hqc⟩
  refine ⟨sec7_c_B r b.fst _ rfl _ hrow hhalfb, ?_⟩
  rcases sec7_corner_B_three r hrot a b hab h7 _ rfl hrow with h3 | h3
  · exact Or.inr (sec7_c_nonneg r hf hpos hdeg3 c.fst _ rfl (sec7_seven_mem r c h7c _ rfl) _
      (hnn _) hsuppc (sec7_corner_three_not479 r hrot b c hbc h7c _ rfl (Or.inr h3)))
  · exact Or.inl (sec7_c_nonneg r hf hpos hdeg3 a.fst _ rfl (sec7_seven_mem r a h7a _ rfl) _
      (hnn _) hsuppa (sec7_corner_three_not479 r hrot z a hza h7a _ rfl (Or.inl h3)))

/-- **Section 7 of the paper (face size seven, lines 1213-1352), the whole estimate.**  This is
exactly what `H1` of the parent reduction asks for, with `phi`'s clauses taken as the hypothesis
`hspec` and `sigma` presented by one of its boundary darts.

The case analysis of `archive/section-7-count-design.md` section 3.  If some corner is one of the
paper's `B` rows `{3,7,8}`, `{3,7,9}`, then `sec7_B_corner` gives `cB` there, `0` at the neighbour
across its triangle and `c1` at the other five: `cB + 5 c1 = 0.0108606`.  Otherwise, if some
boundary edge is *counted* (a face of size 8 or 9 across it), `sec7_edge0` applies to the
presentation rotated to that edge.  Otherwise no corner carries an `8` or a `9` at all
(`sec7_corner_uncounted`), so no corner is the negative row and every charge is non-negative, while
the corner carrying positive `phi` -- which exists because the sum is non-zero -- has a `4` in its
face vector and so contributes `c7 = 153/11704 = 0.0130725`. -/
private theorem sec7_count (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (d : G.Dart)
    (hd : Quot.mk (faceSuccessor r).SameCycle d = σ) (h7 : faceSize r d = 7)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      F v = 0)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → 8 ∉ m → 9 ∉ m → F v = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → F v = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 2 ≤ F v) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ F v))
    (hne : (∑ᶠ v, F v) ≠ 0) :
    (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * F v := by
  have hnum : (0.0095 : ℚ) = 19 / 2000 := by norm_num
  rw [hnum]
  have hzF : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0 := by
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
      = ∑ i ∈ Finset.range 7, (curvature r ((faceSuccessor r)^[i] d).fst - 2 / 209)
          * F ((faceSuccessor r)^[i] d).fst :=
    sec7_sum_localise r hrot hf hpos hdeg3 d h7 (fun v => (curvature r v - 2 / 209) * F v) hz'
  rw [hloc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : faceSuccessor r ((faceSuccessor r)^[0] d) = (faceSuccessor r)^[1] d := rfl
  have hs1 : faceSuccessor r ((faceSuccessor r)^[1] d) = (faceSuccessor r)^[2] d := rfl
  have hs2 : faceSuccessor r ((faceSuccessor r)^[2] d) = (faceSuccessor r)^[3] d := rfl
  have hs3 : faceSuccessor r ((faceSuccessor r)^[3] d) = (faceSuccessor r)^[4] d := rfl
  have hs4 : faceSuccessor r ((faceSuccessor r)^[4] d) = (faceSuccessor r)^[5] d := rfl
  have hs5 : faceSuccessor r ((faceSuccessor r)^[5] d) = (faceSuccessor r)^[6] d := rfl
  have hs6 : faceSuccessor r ((faceSuccessor r)^[6] d) = (faceSuccessor r)^[0] d :=
    faceSuccessor_seven r d h7
  have h70 : faceSize r ((faceSuccessor r)^[0] d) = 7 := by rw [faceSize_iterate]; exact h7
  have h71 : faceSize r ((faceSuccessor r)^[1] d) = 7 := by rw [faceSize_iterate]; exact h7
  have h72 : faceSize r ((faceSuccessor r)^[2] d) = 7 := by rw [faceSize_iterate]; exact h7
  have h73 : faceSize r ((faceSuccessor r)^[3] d) = 7 := by rw [faceSize_iterate]; exact h7
  have h74 : faceSize r ((faceSuccessor r)^[4] d) = 7 := by rw [faceSize_iterate]; exact h7
  have h75 : faceSize r ((faceSuccessor r)^[5] d) = 7 := by rw [faceSize_iterate]; exact h7
  have h76 : faceSize r ((faceSuccessor r)^[6] d) = 7 := by rw [faceSize_iterate]; exact h7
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
  have hq5 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[5] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 5)).symm.trans hd
  have hq6 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[6] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 6)).symm.trans hd
  obtain ⟨hsupp0, hone0, h33470, hhalf0⟩ :=
    hspec ((faceSuccessor r)^[0] d).fst _ rfl ⟨((faceSuccessor r)^[0] d), rfl, hq0⟩
  obtain ⟨hsupp1, hone1, h33471, hhalf1⟩ :=
    hspec ((faceSuccessor r)^[1] d).fst _ rfl ⟨((faceSuccessor r)^[1] d), rfl, hq1⟩
  obtain ⟨hsupp2, hone2, h33472, hhalf2⟩ :=
    hspec ((faceSuccessor r)^[2] d).fst _ rfl ⟨((faceSuccessor r)^[2] d), rfl, hq2⟩
  obtain ⟨hsupp3, hone3, h33473, hhalf3⟩ :=
    hspec ((faceSuccessor r)^[3] d).fst _ rfl ⟨((faceSuccessor r)^[3] d), rfl, hq3⟩
  obtain ⟨hsupp4, hone4, h33474, hhalf4⟩ :=
    hspec ((faceSuccessor r)^[4] d).fst _ rfl ⟨((faceSuccessor r)^[4] d), rfl, hq4⟩
  obtain ⟨hsupp5, hone5, h33475, hhalf5⟩ :=
    hspec ((faceSuccessor r)^[5] d).fst _ rfl ⟨((faceSuccessor r)^[5] d), rfl, hq5⟩
  obtain ⟨hsupp6, hone6, h33476, hhalf6⟩ :=
    hspec ((faceSuccessor r)^[6] d).fst _ rfl ⟨((faceSuccessor r)^[6] d), rfl, hq6⟩
  have hlow0 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[0] d) h70 _ rfl) _ (hnn _) hsupp0 hone0
  have hlow1 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[1] d) h71 _ rfl) _ (hnn _) hsupp1 hone1
  have hlow2 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[2] d) h72 _ rfl) _ (hnn _) hsupp2 hone2
  have hlow3 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[3] d) h73 _ rfl) _ (hnn _) hsupp3 hone3
  have hlow4 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[4] d) h74 _ rfl) _ (hnn _) hsupp4 hone4
  have hlow5 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[5] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[5] d) h75 _ rfl) _ (hnn _) hsupp5 hone5
  have hlow6 := sec7_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[6] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[6] d) h76 _ rfl) _ (hnn _) hsupp6 hone6
  -- first case: some corner is one of the paper's `B` rows
  by_cases hnoB : ∀ v, (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          ≠ {3, 7, 8} ∧
        Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          ≠ {3, 7, 9}
  swap
  · obtain ⟨v, hv, hrow⟩ : ∃ v, (∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = σ) ∧
        (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
            = {3, 7, 8} ∨
          Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
            = {3, 7, 9}) := by
      by_contra hc
      exact hnoB (fun v hv => ⟨fun h => hc ⟨v, hv, Or.inl h⟩, fun h => hc ⟨v, hv, Or.inr h⟩⟩)
    obtain ⟨e, hev, heq⟩ := hv
    obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d v).1 ⟨e, hev, by rw [heq, hd]⟩
    rw [h7] at hi
    rw [← hiv] at hrow
    interval_cases i
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs5 hs6 hs0
        h70 hq0 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs6 hs0 hs1
        h71 hq1 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs0 hs1 hs2
        h72 hq2 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs1 hs2 hs3
        h73 hq3 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs2 hs3 hs4
        h74 hq4 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs3 hs4 hs5
        h75 hq5 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
    · obtain ⟨hB, hnb⟩ := sec7_B_corner r hrot hf hpos hdeg3 σ _ _ _ _ hs4 hs5 hs6
        h76 hq6 F hnn hspec hrow
      rcases hnb with h | h <;> linarith
  -- second case: some boundary edge is counted; rotate the presentation to it
  by_cases hc0 : 8 ≤ faceSize r ((faceSuccessor r)^[0] d).symm ∧ faceSize r ((faceSuccessor r)^[0] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs0 hs1 hs2 hs3 hs4 hs5 hs6
      h70 hq0 F hnn hspec hnoB hc0.1 hc0.2
    linarith
  by_cases hc1 : 8 ≤ faceSize r ((faceSuccessor r)^[1] d).symm ∧ faceSize r ((faceSuccessor r)^[1] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs1 hs2 hs3 hs4 hs5 hs6 hs0
      h71 hq1 F hnn hspec hnoB hc1.1 hc1.2
    linarith
  by_cases hc2 : 8 ≤ faceSize r ((faceSuccessor r)^[2] d).symm ∧ faceSize r ((faceSuccessor r)^[2] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs2 hs3 hs4 hs5 hs6 hs0 hs1
      h72 hq2 F hnn hspec hnoB hc2.1 hc2.2
    linarith
  by_cases hc3 : 8 ≤ faceSize r ((faceSuccessor r)^[3] d).symm ∧ faceSize r ((faceSuccessor r)^[3] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs3 hs4 hs5 hs6 hs0 hs1 hs2
      h73 hq3 F hnn hspec hnoB hc3.1 hc3.2
    linarith
  by_cases hc4 : 8 ≤ faceSize r ((faceSuccessor r)^[4] d).symm ∧ faceSize r ((faceSuccessor r)^[4] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs4 hs5 hs6 hs0 hs1 hs2 hs3
      h74 hq4 F hnn hspec hnoB hc4.1 hc4.2
    linarith
  by_cases hc5 : 8 ≤ faceSize r ((faceSuccessor r)^[5] d).symm ∧ faceSize r ((faceSuccessor r)^[5] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs5 hs6 hs0 hs1 hs2 hs3 hs4
      h75 hq5 F hnn hspec hnoB hc5.1 hc5.2
    linarith
  by_cases hc6 : 8 ≤ faceSize r ((faceSuccessor r)^[6] d).symm ∧ faceSize r ((faceSuccessor r)^[6] d).symm ≤ 9
  · have h := sec7_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ _ _ hs6 hs0 hs1 hs2 hs3 hs4 hs5
      h76 hq6 F hnn hspec hnoB hc6.1 hc6.2
    linarith
  -- third case: no counted edge, so no corner carries an `8` or a `9`
  have hu0 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[6] d) ((faceSuccessor r)^[0] d) hs6 h70
    _ rfl hc0 hc6
  have hu1 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[0] d) ((faceSuccessor r)^[1] d) hs0 h71
    _ rfl hc1 hc0
  have hu2 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[1] d) ((faceSuccessor r)^[2] d) hs1 h72
    _ rfl hc2 hc1
  have hu3 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[2] d) ((faceSuccessor r)^[3] d) hs2 h73
    _ rfl hc3 hc2
  have hu4 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[3] d) ((faceSuccessor r)^[4] d) hs3 h74
    _ rfl hc4 hc3
  have hu5 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[4] d) ((faceSuccessor r)^[5] d) hs4 h75
    _ rfl hc5 hc4
  have hu6 := sec7_corner_uncounted r hrot hf hpos hdeg3 ((faceSuccessor r)^[5] d) ((faceSuccessor r)^[6] d) hs5 h76
    _ rfl hc6 hc5
  have hnz0 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[0] d) h70 _ rfl) _ (hnn _) hsupp0
    (fun hrow => hu0.2 (by rw [hrow]; decide))
  have hnz1 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[1] d) h71 _ rfl) _ (hnn _) hsupp1
    (fun hrow => hu1.2 (by rw [hrow]; decide))
  have hnz2 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[2] d) h72 _ rfl) _ (hnn _) hsupp2
    (fun hrow => hu2.2 (by rw [hrow]; decide))
  have hnz3 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[3] d) h73 _ rfl) _ (hnn _) hsupp3
    (fun hrow => hu3.2 (by rw [hrow]; decide))
  have hnz4 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[4] d) h74 _ rfl) _ (hnn _) hsupp4
    (fun hrow => hu4.2 (by rw [hrow]; decide))
  have hnz5 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[5] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[5] d) h75 _ rfl) _ (hnn _) hsupp5
    (fun hrow => hu5.2 (by rw [hrow]; decide))
  have hnz6 := sec7_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[6] d).fst _ rfl
    (sec7_seven_mem r ((faceSuccessor r)^[6] d) h76 _ rfl) _ (hnn _) hsupp6
    (fun hrow => hu6.2 (by rw [hrow]; decide))
  obtain ⟨i, hi, hposF⟩ := sec7_exists_pos r hrot hf hpos hdeg3 d h7 F hnn hzF hne
  interval_cases i
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[0] d).fst)).val := by
      by_contra h4n
      rw [hsupp0 h4n hu0.1 hu0.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[0] d) h70 _ rfl) h4 hu0.1 hu0.2 _ h33470 hhalf0
    linarith
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[1] d).fst)).val := by
      by_contra h4n
      rw [hsupp1 h4n hu1.1 hu1.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[1] d) h71 _ rfl) h4 hu1.1 hu1.2 _ h33471 hhalf1
    linarith
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[2] d).fst)).val := by
      by_contra h4n
      rw [hsupp2 h4n hu2.1 hu2.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[2] d) h72 _ rfl) h4 hu2.1 hu2.2 _ h33472 hhalf2
    linarith
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[3] d).fst)).val := by
      by_contra h4n
      rw [hsupp3 h4n hu3.1 hu3.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[3] d) h73 _ rfl) h4 hu3.1 hu3.2 _ h33473 hhalf3
    linarith
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[4] d).fst)).val := by
      by_contra h4n
      rw [hsupp4 h4n hu4.1 hu4.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[4] d) h74 _ rfl) h4 hu4.1 hu4.2 _ h33474 hhalf4
    linarith
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[5] d).fst)).val := by
      by_contra h4n
      rw [hsupp5 h4n hu5.1 hu5.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[5] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[5] d) h75 _ rfl) h4 hu5.1 hu5.2 _ h33475 hhalf5
    linarith
  · have h4 : (4 : ℕ) ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[6] d).fst)).val := by
      by_contra h4n
      rw [hsupp6 h4n hu6.1 hu6.2] at hposF
      exact absurd hposF (lt_irrefl 0)
    have hb := sec7_c_four r hf hpos hdeg3 ((faceSuccessor r)^[6] d).fst _ rfl
      (sec7_seven_mem r ((faceSuccessor r)^[6] d) h76 _ rfl) h4 hu6.1 hu6.2 _ h33476 hhalf6
    linarith

/-- `faceSize` is constant along a face, in the form the target's `Quot.lift` needs. -/
private theorem faceSize_const (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- **Section 7 of the paper (lines 1213-1352, table 7.1), the charge bound for a 7-face**,
= Proposition 3.4 (ii) = `def H1` of `reductions/opg-...R2.H3.R2.H1.R3.H3.R1.lean`
(`work/real-r3-h3-r1.lean`), restated against the locally copied definitions.

The counting argument itself is `sec7_count`; all that is left here is to present `sigma` by one of
its boundary darts and to read the non-negativity of the pairing off table 7.1.  The latter needs
the classification `sec7_vertex_classify`, because the table's catch-all row is a *list* of seven
vectors rather than a blanket clause: a vertex incident to `sigma` lies on a 7-face, so if it has a
`4`, an `8` or a `9` among its face sizes it is one of the ten rows of table 7.1, and each row is
either pinned to `1`, bounded below by `1/2`, or in the list; and if it has none of the three, the
support row makes the pairing vanish. -/
private theorem sec7_r3_target :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
    ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
    (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
    ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
      (σ : Quot (faceSuccessor r).SameCycle),
      Quot.lift (faceSize r) (faceSize_const r) σ = 7 →
      (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
      (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        φ v (Sum.inl σ) = 0) →
      (∀ v (m : Multiset ℕ),
        Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
        (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        (4 ∉ m → 8 ∉ m → 9 ∉ m → φ v (Sum.inl σ) = 0) ∧
        (m = {4, 7, 8} ∨ m = {4, 7, 9} → φ v (Sum.inl σ) = 1) ∧
        (m = {3, 3, 4, 7} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
        (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
          m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ φ v (Sum.inl σ))) →
      (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) := by
  classical
  intro n G hG r hrot hf hpos φ σ hsize hne hzero htab
  have hdeg3 := hG.2.1
  obtain ⟨d0, rfl⟩ := Quot.exists_rep σ
  have h7 : faceSize r d0 = 7 := hsize
  -- every dart representing `sigma` lies on the 7-face
  have hface : ∀ e : G.Dart, Quot.mk (faceSuccessor r).SameCycle e
      = Quot.mk (faceSuccessor r).SameCycle d0 → faceSize r e = 7 := by
    intro e he
    have hsc : (faceSuccessor r).SameCycle d0 e :=
      ((Equiv.Perm.SameCycle.equivalence (faceSuccessor r)).eqvGen_iff).1
        (Quot.eqvGen_exact he.symm)
    rw [← faceSize_const r d0 e hsc]; exact h7
  -- the pairing is non-negative on the 7-face: a corner is one of the ten rows of table 7.1, and
  -- every row of the table is either `1`, at least `1/2`, or forced to vanish by the support row
  have hnn : ∀ v, 0 ≤ φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    intro v
    by_cases hinc : ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0
    · obtain ⟨hsupp, hone, h3347, hhalf⟩ := htab v _ rfl hinc
      obtain ⟨e, hev, heq⟩ := hinc
      have h7v : (7 : ℕ) ∈ Multiset.map (faceSize r)
          (Finset.univ.filter fun x : G.Dart => x.fst = v).val := by
        have hmem := sec7_seven_mem r e (hface e heq) _ rfl
        rw [hev] at hmem
        exact hmem
      by_cases hsp : 4 ∈ Multiset.map (faceSize r)
            (Finset.univ.filter fun x : G.Dart => x.fst = v).val ∨
          8 ∈ Multiset.map (faceSize r)
            (Finset.univ.filter fun x : G.Dart => x.fst = v).val ∨
          9 ∈ Multiset.map (faceSize r)
            (Finset.univ.filter fun x : G.Dart => x.fst = v).val
      · rcases sec7_vertex_classify r hf hpos hdeg3 v _ rfl h7v hsp with
          h | h | h | h | h | h | h | h | h | h
        · linarith [hhalf (Or.inl h)]
        · linarith [hhalf (Or.inr (Or.inl h))]
        · linarith [hhalf (Or.inr (Or.inr (Or.inl h)))]
        · linarith [hhalf (Or.inr (Or.inr (Or.inr (Or.inl h))))]
        · linarith [hhalf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
        · rw [hone (Or.inl h)]; norm_num
        · rw [hone (Or.inr h)]; norm_num
        · linarith [hhalf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]
        · linarith [hhalf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))]
        · linarith [h3347 h]
      · simp only [not_or] at hsp
        rw [hsupp hsp.1 hsp.2.1 hsp.2.2]
    · rw [hzero v hinc]
  exact sec7_count r hrot hf hpos hdeg3 _ d0 rfl h7
    (fun v => φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0))) hnn hzero htab hne

end OMA.Sec7R3

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H3_R1.H1 :=
  OMA.Sec7R3.sec7_r3_target
