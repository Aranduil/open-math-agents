import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1

-- Credit: @para1lel

/-!
An independent set of centers extends to a partition when each center has a
private neighbor and no vertex is adjacent to more than two centers. Reserve
one private neighbor per center. The remaining two neighbors per center
satisfy Hall's condition by double counting, and a matching supplies the
third vertex in each triple. The residual cases distinguish bipartite graphs.
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1

open SimpleGraph OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

private def PrivateNeighborCenters {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  ∃ c : Fin k ↪ V,
    (∀ i j, ¬ G.Adj (c i) (c j)) ∧
    (∀ i, ∃ x, G.Adj (c i) x ∧ ∀ j, j ≠ i → ¬ G.Adj (c j) x) ∧
    ∀ x, (Finset.univ.filter fun i => G.Adj (c i) x).card ≤ 2

private theorem partition_of_privateNeighborCenters {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (size : Fintype.card V = 3 * k)
    (cubic : G.IsRegularOfDegree 3) (cert : PrivateNeighborCenters G k) :
    HasP3Partition G k := by
  classical
  obtain ⟨c, independent, priv, two⟩ := cert
  choose first hfirst hpriv using priv
  let remaining (i : Fin k) := (G.neighborFinset (c i)).erase (first i)
  have twoRemaining (i : Fin k) : (remaining i).card = 2 := by
    rw [show remaining i = _ from rfl,
      Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hfirst i)),
      G.card_neighborFinset_eq_degree, cubic (c i)]
  have hall (T : Finset (Fin k)) : T.card ≤ (T.biUnion remaining).card := by
    let U := T.biUnion remaining
    let r (i : Fin k) (v : V) : Prop := v ∈ remaining i
    have lower (i : Fin k) (hi : i ∈ T) : (2 : ℕ) ≤ (U.bipartiteAbove r i).card := by
      have h : remaining i ⊆ U.bipartiteAbove r i := fun v hv =>
        (Finset.mem_bipartiteAbove r).mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hv⟩, hv⟩
      exact (twoRemaining i).ge.trans (Finset.card_le_card h)
    have upper (v : V) (_ : v ∈ U) : ((T.bipartiteBelow r v).card : ℕ) ≤ 2 := by
      have h : T.bipartiteBelow r v ⊆ Finset.univ.filter (fun i => G.Adj (c i) v) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset _ _).mp
          (Finset.mem_erase.mp ((Finset.mem_bipartiteBelow r).mp hi).2).2⟩
      exact (Finset.card_le_card h).trans (two v)
    have count := Finset.card_nsmul_le_card_nsmul (R := ℕ) r lower upper
    rw [Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at count
    exact Nat.le_of_mul_le_mul_right count (by decide)
  obtain ⟨last, last_injective, hlast⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' remaining).mp hall
  have adjacentLast (i : Fin k) : G.Adj (c i) (last i) :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (hlast i)).2
  have firstInjective : Function.Injective first := by
    intro i j same
    by_contra hne
    exact hpriv j i hne (same ▸ hfirst i)
  have firstNeCenter (i j : Fin k) : first i ≠ c j := fun e =>
    independent i j (e ▸ hfirst i)
  have lastNeCenter (i j : Fin k) : last i ≠ c j := fun e =>
    independent i j (e ▸ adjacentLast i)
  have lastNeFirst (i j : Fin k) : last i ≠ first j := by
    intro e
    by_cases same : i = j
    · subst j
      exact (Finset.mem_erase.mp (hlast i)).1 e
    · exact hpriv j i same (e ▸ adjacentLast i)
  let label : Fin k × Fin 3 → V := fun p => ![first p.1, c p.1, last p.1] p.2
  have injective : Function.Injective label := by
    rintro ⟨i, a⟩ ⟨j, b⟩ eq
    fin_cases a <;> fin_cases b <;> simp [label] at eq
    · exact Prod.ext (firstInjective eq) rfl
    · exact (firstNeCenter i j eq).elim
    · exact (lastNeFirst j i eq.symm).elim
    · exact (firstNeCenter j i eq.symm).elim
    · exact Prod.ext eq rfl
    · exact (lastNeCenter j i eq.symm).elim
    · exact (lastNeFirst i j eq).elim
    · exact (lastNeCenter i j eq).elim
    · exact Prod.ext (last_injective eq) rfl
  have card : Fintype.card (Fin k × Fin 3) = Fintype.card V := by
    simp [size, Nat.mul_comm]
  let equiv := Equiv.ofBijective label
    ((Fintype.bijective_iff_injective_and_card label).mpr ⟨injective, card⟩)
  refine ⟨equiv, fun i => ?_⟩
  change G.Adj (label (i, 0)) (label (i, 1)) ∧ G.Adj (label (i, 1)) (label (i, 2))
  simpa [label] using And.intro (hfirst i).symm (adjacentLast i)

private def Nontraceable {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
    ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))

/-- The bipartite residual without a private-neighbor center system. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 → Nontraceable G →
    ¬ PrivateNeighborCenters G k → G.Colorable 2 → HasP3Partition G k

/-- The nonbipartite residual without a private-neighbor center system. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 → Nontraceable G →
    ¬ PrivateNeighborCenters G k → ¬ G.Colorable 2 → HasP3Partition G k

theorem main : H1 → H2 → OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1.H2 := by
  intro h1 h2 V _ G _ k size cubic connected trace
  by_cases cert : PrivateNeighborCenters G k
  · exact partition_of_privateNeighborCenters G size cubic cert
  by_cases bipartite : G.Colorable 2
  · exact h1 V G k size cubic connected trace cert bipartite
  · exact h2 V G k size cubic connected trace cert bipartite

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1
