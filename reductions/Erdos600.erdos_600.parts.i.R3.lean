import FormalConjectures.ErdosProblems.«600»

/-
Erdos 600(i): a transversal for the old edges used by new triangles.
Credit: @TheBeems. The graph interpretation follows R1 by @Oceanswave.
Both inputs are hypotheses. H1 only asks about extremizers at the first
threshold. H2 is a finite packing problem with a cubic bound.

Suggested proof of H2: for each nonedge with 1 to r common neighbors
take the set of old edges from its endpoints to those common neighbors.
Pack pairwise disjoint such sets maximally. Among the packed nonedges
neither a matching of size m nor a star with m independent leaves can
occur: adding those m edges creates no triangle using two new edges,
and each old edge gains at most one triangle. Thus a maximal matching
covers the packing by fewer than 2m vertices. Each vertex has fewer
than r*m^2 packed neighbors: among that many leaves either some leaf
has at least r*m neighbors there (its neighborhood has maximum degree
at most r-1), or the greedy independent set bound applies directly.
In both cases one gets m independent leaves. Both orientations of all
old edges in the packing therefore give a transversal of size at most
8*r^2*m^3. The open asymptotic issue is to exclude bounded transversals.
-/

namespace OMA.R_Erdos600_erdos_600_parts_i_R3

open Filter
open scoped Classical

/-- At the old threshold some extremizer avoids every bounded transversal. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), Erdos600.eFunction n r = G.edgeFinset.card + 1 ∧
      (∀ x y : Fin n, G.Adj x y →
        let W := Finset.univ.filter fun z : Fin n => G.Adj x z ∧ G.Adj y z
        1 ≤ W.card ∧ W.card < r) ∧
      ∀ D : Finset (Fin n × Fin n), D.card ≤ B →
        ∃ x y : Fin n, x ≠ y ∧ ¬ G.Adj x y ∧
          let W := Finset.univ.filter fun z : Fin n => G.Adj x z ∧ G.Adj y z
          1 ≤ W.card ∧ W.card ≤ r ∧ ∀ z ∈ W, (x,z) ∉ D ∧ (y,z) ∉ D

/-- Finite packing bound if fewer than m extra edges are available. -/
def H2 : Prop :=
  ∀ r m n : ℕ, 2 ≤ r → 1 ≤ m → ∀ G : SimpleGraph (Fin n),
    (∀ x y : Fin n, G.Adj x y →
      let W := Finset.univ.filter fun z : Fin n => G.Adj x z ∧ G.Adj y z
      1 ≤ W.card ∧ W.card < r) →
    Erdos600.eFunction n (r + 1) ≤ G.edgeFinset.card + m →
    ∃ D : Finset (Fin n × Fin n), D.card ≤ 8 * r ^ 2 * m ^ 3 ∧
      ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y →
        let W := Finset.univ.filter fun z : Fin n => G.Adj x z ∧ G.Adj y z
        1 ≤ W.card → W.card ≤ r → ∃ z ∈ W, (x,z) ∈ D ∨ (y,z) ∈ D

theorem main : H1 → H2 → type_of% @Erdos600.erdos_600.parts.i := by
  intro hfree hpack r hr
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨j, hj⟩ := exists_nat_gt b
  let m := j + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  filter_upwards [hfree r hr (8 * r ^ 2 * m ^ 3)] with n hn
  obtain ⟨G, hsize, hload, havoid⟩ := hn
  have hmore : G.edgeFinset.card + m < Erdos600.eFunction n (r + 1) := by
    by_contra! h
    obtain ⟨D, hD, hhit⟩ := hpack r m n hr hm G hload h
    obtain ⟨x, y, hxy, hnon, hl, hu, hsafe⟩ := havoid D hD
    obtain ⟨z, hz, hx | hy⟩ := hhit x y hxy hnon hl hu
    · exact (hsafe z hz).1 hx
    · exact (hsafe z hz).2 hy
  have hgap : j + Erdos600.eFunction n r ≤ Erdos600.eFunction n (r + 1) := by
    dsimp [m] at hmore
    omega
  apply hj.le.trans
  rw [le_sub_iff_add_le]
  exact_mod_cast hgap

end OMA.R_Erdos600_erdos_600_parts_i_R3