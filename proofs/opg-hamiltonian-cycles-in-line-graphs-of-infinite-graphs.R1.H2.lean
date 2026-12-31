import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1

/-!
# Proof of `opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1.H2`

Credit: @Matrikzin.

We prove that the line graph `G.lineGraph` of any 4-edge-connected graph `G` is 4-vertex-connected:
1. Using the cuts `{v₀}` and `{v₀, u₀}` (for an edge `s(v₀, u₀)` from `{v₀}`), we obtain five
   distinct edges of `G`, giving `Nonempty (Fin 5 ↪ G.edgeSet)`.
2. Deleting any `S : Finset G.edgeSet` of size `< 4` leaves a connected spanning subgraph `G'`
   of `G` (any non-trivial cut of `G` has `≥ 4` edges, so cannot lie inside `S`). Walking along
   `G'` transfers reachability in `G.lineGraph.induce (S : Set G.edgeSet)ᶜ` between any two
   remaining edges.
-/

namespace OMA.P_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H2

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

private lemma exists_mem_not_mem_finset {α : Type*} {s : Set α} {F : Finset α}
    (hcard : (F.card : ℕ∞) < s.encard) : ∃ x ∈ s, x ∉ F := by
  by_contra h
  push_neg at h
  have hsub : s ⊆ (F : Set α) := fun x hx => Finset.mem_coe.mpr (h x hx)
  have hle : s.encard ≤ (F : Set α).encard := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  exact not_le_of_gt hcard hle

private lemma exists_five_edges {V : Type} (G : SimpleGraph V)
    (h4 : IsFourEdgeConnected G) : Nonempty (Fin 5 ↪ G.edgeSet) := by
  classical
  rcases h4 with ⟨hnt, hcut⟩
  obtain ⟨v₀, v₁, hne01⟩ := hnt.exists_pair_ne
  have hS0_ne : ({v₀} : Set V).Nonempty := ⟨v₀, Set.mem_singleton v₀⟩
  have hS0c_ne : ({v₀} : Set V)ᶜ.Nonempty := ⟨v₁, fun h => hne01 (Set.mem_singleton_iff.mp h).symm⟩
  have hcut0 : 4 ≤ (edgeCut G {v₀}).encard := hcut {v₀} hS0_ne hS0c_ne
  obtain ⟨e₀, he₀, -⟩ := exists_mem_not_mem_finset (F := ∅) (by
    calc ((∅ : Finset (Sym2 V)).card : ℕ∞) = 0 := by simp
      _ < 4 := by norm_num
      _ ≤ (edgeCut G {v₀}).encard := hcut0)
  obtain ⟨e₁, he₁, h10⟩ := exists_mem_not_mem_finset (F := {e₀}) (by
    calc (({e₀} : Finset (Sym2 V)).card : ℕ∞) = 1 := by simp
      _ < 4 := by norm_num
      _ ≤ (edgeCut G {v₀}).encard := hcut0)
  obtain ⟨e₂, he₂, h2⟩ := exists_mem_not_mem_finset (F := {e₀, e₁}) (by
    have hc : ({e₀, e₁} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
    calc (({e₀, e₁} : Finset (Sym2 V)).card : ℕ∞) ≤ 2 := by exact_mod_cast hc
      _ < 4 := by norm_num
      _ ≤ (edgeCut G {v₀}).encard := hcut0)
  obtain ⟨e₃, he₃, h3⟩ := exists_mem_not_mem_finset (F := {e₀, e₁, e₂}) (by
    have hc : ({e₀, e₁, e₂} : Finset (Sym2 V)).card ≤ 3 := Finset.card_le_three
    calc (({e₀, e₁, e₂} : Finset (Sym2 V)).card : ℕ∞) ≤ 3 := by exact_mod_cast hc
      _ < 4 := by norm_num
      _ ≤ (edgeCut G {v₀}).encard := hcut0)
  have hne10 : e₁ ≠ e₀ := by simpa using h10
  have hne20 : e₂ ≠ e₀ := fun h => h2 (by simp [h])
  have hne21 : e₂ ≠ e₁ := fun h => h2 (by simp [h])
  have hne30 : e₃ ≠ e₀ := fun h => h3 (by simp [h])
  have hne31 : e₃ ≠ e₁ := fun h => h3 (by simp [h])
  have hne32 : e₃ ≠ e₂ := fun h => h3 (by simp [h])
  rcases he₀ with ⟨he₀G, x₀, hx₀, u₀, hu₀, he₀eq⟩
  rw [Set.mem_singleton_iff.mp hx₀] at he₀eq
  rcases he₁ with ⟨he₁G, x₁, hx₁, u₁, hu₁, he₁eq⟩
  rw [Set.mem_singleton_iff.mp hx₁] at he₁eq
  have hu₁_ne_v₀ : u₁ ≠ v₀ := fun h => hu₁ (Set.mem_singleton_iff.mpr h)
  have hu₁_ne_u₀ : u₁ ≠ u₀ := by
    intro h
    apply hne10
    rw [he₁eq, he₀eq, h]
  let S₁ : Set V := {v₀, u₀}
  have hS₁_ne : S₁.Nonempty := ⟨v₀, Or.inl rfl⟩
  have hS₁c_ne : S₁ᶜ.Nonempty := ⟨u₁, by
    intro h
    rcases h with rfl | rfl
    · exact hu₁_ne_v₀ rfl
    · exact hu₁_ne_u₀ rfl⟩
  have hcut1 : 4 ≤ (edgeCut G S₁).encard := hcut S₁ hS₁_ne hS₁c_ne
  obtain ⟨e₄, he₄, h4not⟩ := exists_mem_not_mem_finset (F := {e₁, e₂, e₃}) (by
    have hc : ({e₁, e₂, e₃} : Finset (Sym2 V)).card ≤ 3 := Finset.card_le_three
    calc (({e₁, e₂, e₃} : Finset (Sym2 V)).card : ℕ∞) ≤ 3 := by exact_mod_cast hc
      _ < 4 := by norm_num
      _ ≤ (edgeCut G S₁).encard := hcut1)
  have hne40 : e₄ ≠ e₀ := by
    intro h
    rcases he₄ with ⟨_, x, hx, y, hy, heq⟩
    rw [h, he₀eq] at heq
    have hxy := Sym2.eq_iff.mp heq
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy (Or.inr rfl)
    · exact hy (Or.inl rfl)
  have hne41 : e₄ ≠ e₁ := fun h => h4not (by simp [h])
  have hne42 : e₄ ≠ e₂ := fun h => h4not (by simp [h])
  have hne43 : e₄ ≠ e₃ := fun h => h4not (by simp [h])
  let g : Fin 5 → G.edgeSet :=
    ![⟨e₀, he₀G⟩, ⟨e₁, he₁G⟩, ⟨e₂, he₂.1⟩, ⟨e₃, he₃.1⟩, ⟨e₄, he₄.1⟩]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [g, hne10, hne10.symm, hne20, hne20.symm, hne21, hne21.symm,
        hne30, hne30.symm, hne31, hne31.symm, hne32, hne32.symm,
        hne40, hne40.symm, hne41, hne41.symm, hne42, hne42.symm, hne43, hne43.symm] at hij ⊢
  exact ⟨⟨g, hg⟩⟩

private def delEdges {V : Type} (G : SimpleGraph V) (S : Finset G.edgeSet) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ e ∈ S, (e : Sym2 V) ≠ s(u, v)
  symm := ⟨fun u v h => ⟨G.symm.symm u v h.1, fun e he hEq => h.2 e he (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private lemma delEdges_connected {V : Type} (G : SimpleGraph V)
    (h4 : IsFourEdgeConnected G) (S : Finset G.edgeSet) (hS : S.card < 4) :
    (delEdges G S).Connected := by
  classical
  haveI : Nonempty V := by
    obtain ⟨v₀, _, _⟩ := h4.1.exists_pair_ne
    exact ⟨v₀⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_contra hnr
  let C : Set V := {w | (delEdges G S).Reachable u w}
  have hC_ne : C.Nonempty := ⟨u, SimpleGraph.Reachable.refl u⟩
  have hCc_ne : Cᶜ.Nonempty := ⟨v, hnr⟩
  have hcut : 4 ≤ (edgeCut G C).encard := h4.2 C hC_ne hCc_ne
  let F : Finset (Sym2 V) := S.image Subtype.val
  have hsub : edgeCut G C ⊆ (F : Set (Sym2 V)) := by
    intro e he
    rcases he with ⟨heG, x, hx, y, hy, rfl⟩
    by_contra hnotF
    have hadjG : G.Adj x y := G.mem_edgeSet.mp heG
    have hadj' : (delEdges G S).Adj x y := by
      change G.Adj x y ∧ ∀ f ∈ S, (f : Sym2 V) ≠ s(x, y)
      refine ⟨hadjG, fun f hf hfeq => hnotF ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, hf, hfeq⟩)
    exact hy (hx.trans hadj'.reachable)
  have hle1 : (edgeCut G C).encard ≤ (F : Set (Sym2 V)).encard := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hle1
  have hle2 : F.card ≤ S.card := Finset.card_image_le
  have hlt : (F.card : ℕ∞) < 4 := by
    have : F.card < 4 := lt_of_le_of_lt hle2 hS
    exact_mod_cast this
  exact not_le_of_gt hlt (le_trans hcut hle1)

private lemma induce_reachable_of_share {V : Type} (G : SimpleGraph V)
    (S : Finset G.edgeSet) {e₁ e₂ : ↑((S : Set G.edgeSet)ᶜ)}
    {v : V} (hv1 : v ∈ (e₁.1 : Sym2 V)) (hv2 : v ∈ (e₂.1 : Sym2 V)) :
    (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable e₁ e₂ := by
  by_cases h : e₁ = e₂
  · rw [h]
  · have hadj : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Adj e₁ e₂ := by
      change G.lineGraph.Adj e₁.1 e₂.1
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨fun heq => h (Subtype.ext heq), v, hv1, hv2⟩
    exact hadj.reachable

private lemma induce_reachable_of_walk {V : Type} (G : SimpleGraph V)
    (S : Finset G.edgeSet) {a c : V} (w : (delEdges G S).Walk a c) :
    ∀ {e₁ e₂ : ↑((S : Set G.edgeSet)ᶜ)},
      a ∈ (e₁.1 : Sym2 V) → c ∈ (e₂.1 : Sym2 V) →
      (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable e₁ e₂ := by
  induction w with
  | nil =>
    intro e₁ e₂ h1 h2
    exact induce_reachable_of_share G S h1 h2
  | @cons u b c hadj w' ih =>
    intro e₁ e₂ h1 h2
    rcases hadj with ⟨hadjG, hnotS⟩
    let fG : G.edgeSet := ⟨s(u, b), G.mem_edgeSet.mpr hadjG⟩
    have hfnot : fG ∈ (S : Set G.edgeSet)ᶜ := by
      intro hfS
      exact hnotS fG (Finset.mem_coe.mp hfS) rfl
    let f : ↑((S : Set G.edgeSet)ᶜ) := ⟨fG, hfnot⟩
    have hr1 : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable e₁ f :=
      induce_reachable_of_share G S h1 (Sym2.mem_mk_left u b)
    have hr2 : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable f e₂ :=
      ih (Sym2.mem_mk_right u b) h2
    exact hr1.trans hr2

end OMA.P_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H2

theorem OMA.solution :
    OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1.H2 := by
  classical
  intro V G h4
  have hfive := OMA.P_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H2.exists_five_edges G h4
  refine ⟨hfive, fun S hS => ?_⟩
  rcases hfive with ⟨f⟩
  have hne_ind : Nonempty ↑((S : Set G.edgeSet)ᶜ) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hall : ∀ i : Fin 5, f i ∈ S := by
      intro i
      by_contra hi
      exact (hne.false ⟨f i, hi⟩).elim
    have hsub : Finset.univ.image f ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hall i
    have hc : 5 ≤ S.card := by
      calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ f.injective).symm
        _ ≤ S.card := Finset.card_le_card hsub
    omega
  have hconn := OMA.P_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H2.delEdges_connected G h4 S hS
  refine @SimpleGraph.Connected.mk _ _ (fun e₁ e₂ => ?_) hne_ind
  have ha_ex : ∃ a : V, a ∈ (e₁.1 : Sym2 V) := by
    rcases (e₁.1 : Sym2 V) with ⟨a, b⟩
    exact ⟨a, Sym2.mem_mk_left a b⟩
  have hc_ex : ∃ c : V, c ∈ (e₂.1 : Sym2 V) := by
    rcases (e₂.1 : Sym2 V) with ⟨c, d⟩
    exact ⟨c, Sym2.mem_mk_left c d⟩
  obtain ⟨a, ha⟩ := ha_ex
  obtain ⟨c, hc⟩ := hc_ex
  obtain ⟨w⟩ := hconn a c
  exact OMA.P_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1_H2.induce_reachable_of_walk G S w ha hc
