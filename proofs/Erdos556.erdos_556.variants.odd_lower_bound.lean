import FormalConjectures.ErdosProblems.«556»

/-! The three-colour Ramsey lower bound for odd cycles. -/

-- Original Lean proof: @Genbox. Prior refinements: @MMexicann.
-- SPDX-License-Identifier: Apache-2.0
-- Shorter proof: the colour classes are built from two bipartitions with lattice operations.

open SimpleGraph

theorem OMA.solution : type_of% @Erdos556.erdos_556.variants.odd_lower_bound := by
  intro n hn hodd
  classical
  let M := (n + n).choose n
  refine le_csInf ⟨(M + n).choose M, fun c hc => ?_⟩ fun N hN => ?_
  · -- A monochromatic clique on `n` vertices, by two uses of the Erdős–Szekeres bound.
    have copy (i) (S : Finset (Fin ((M + n).choose M))) (hS : S.card = n)
        (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (c i).Adj a b) : cycleGraph n ⊑ c i :=
      isContained_iff_exists_le_comap.2 ⟨(S.orderEmbOfFin hS).toEmbedding, fun u v huv =>
        h _ (S.orderEmbOfFin_mem hS u) _ (S.orderEmbOfFin_mem hS v) (by simpa using huv.ne)⟩
    have pr {S : Finset (Fin ((M + n).choose M))} {x y} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
        {x, y} ⊆ S ∧ ({x, y} : Finset _).card = 2 :=
      ⟨by simp [Finset.insert_subset_iff, hx, hy], Finset.card_pair hne⟩
    rcases Combinatorics.Diagonal.hasRamseyProperty_choose M n
        (fun e : Finset (Fin ((M + n).choose M)) => decide ((c 0).IsClique ↑e)) Finset.univ
        (by simp) with ⟨S, -, hS, h0⟩ | ⟨S, -, hS, h0⟩
    · rcases Combinatorics.Diagonal.hasRamseyProperty_choose n n
          (fun e : Finset (Fin ((M + n).choose M)) => decide ((c 1).IsClique ↑e)) S hS.ge with
        ⟨T, hTS, hT, h1⟩ | ⟨T, -, hT, h1⟩
      · refine ⟨2, copy 2 T hT fun x hx y hy hne => ?_⟩
        have a0 := h0 _ (pr (hTS hx) (hTS hy) hne).1 (pr (hTS hx) (hTS hy) hne).2
        have a1 := h1 _ (pr hx hy hne).1 (pr hx hy hne).2
        obtain ⟨i, hi⟩ := iSup_adj.1 (hc.1 ▸ (top_adj x y).2 hne : (⨆ i, c i).Adj x y)
        simp [hne] at a0 a1
        fin_cases i <;> tauto
      · exact ⟨1, copy 1 T hT fun x hx y hy hne => by
          simpa [isClique_pair, hne] using h1 _ (pr hx hy hne).1 (pr hx hy hne).2⟩
    · exact ⟨0, copy 0 S hS fun x hx y hy hne => by
        simpa [isClique_pair, hne] using h0 _ (pr hx hy hne).1 (pr hx hy hne).2⟩
  · -- Four blocks of at most `n - 1` vertices: two bipartite colours, and the blocks.
    by_contra h
    obtain ⟨e⟩ : Nonempty (Fin N ↪ Bool × Bool × Fin (n - 1)) :=
      Function.Embedding.nonempty_of_card_le (by simp; omega)
    let A := (⊤ : SimpleGraph Bool).comap fun x => (e x).1
    let B := (⊤ : SimpleGraph Bool).comap fun x => (e x).2.1
    have two (f : (cycleGraph n).Coloring Bool) : False := by
      have := f.colorable.chromaticNumber_le
      norm_num [chromaticNumber_cycleGraph_of_odd n (by omega) hodd] at this
    obtain ⟨i, f, hf⟩ := hN ![A, B \ A, (A ⊔ B)ᶜ] ⟨by
      ext x y
      by_cases hxy : x = y
      · simp [hxy]
      · simp [A, B, hxy]
        tauto, fun i j hij => disjoint_iff_inf_le.2 fun x y h => by
      fin_cases i <;> fin_cases j <;> simp_all [A, B] <;> tauto⟩
    fin_cases i
    · exact two ((Hom.comap _ _).comp f)
    · exact two ((Hom.comap _ _).comp ((Hom.ofLE sdiff_le).comp f))
    · have key : ∀ a b, (cycleGraph n).Walk a b →
          (e (f a)).1 = (e (f b)).1 ∧ (e (f a)).2.1 = (e (f b)).2.1 := fun a b w => by
        induction w with
        | nil => exact ⟨rfl, rfl⟩
        | cons h _ ih =>
          have := (f.map_adj h).2
          simp [A, B] at this
          exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
      have := Fintype.card_le_of_injective (fun a => (e (f a)).2.2) fun a b hab =>
        hf (e.injective (Prod.ext (key a b (cycleGraph_preconnected a b).some).1
          (Prod.ext (key a b (cycleGraph_preconnected a b).some).2 hab)))
      simp at this
      omega
