import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1

/-
Proof of `OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1.H2`
(weighted mass propagation and Laplacian maximum principle for iterated line graphs).

Author: Xavier Butler (with AI research assistance).

Strategy:
For any finite simple graph `G` on `V`, let `X_j = L^j(G)` be its `j`-th iterated line graph,
`deg_j(u)` the degree of `u` in `X_j`, `ex_j(u) = (deg_j(u) - 2) / 2^j` its normalized excess,
and `lap_j(u) = ∑_{v ~ u} (ex_j(u) - ex_j(v))` the graph Laplacian of normalized excess.

1. For every edge `e = {u, v}` of `X_j`, `deg_{j+1}(e) = deg_j(u) + deg_j(v) - 2`, so
   `ex_{j+1}(e) = (ex_j(u) + ex_j(v)) / 2`.
2. Summing over the neighbors of `e` in `L(X_j)` yields the exact Laplacian identity
     `lap_{j+1}({u, v}) = (lap_j(u) + lap_j(v)) / 2 - 2^(j - 1) * (ex_j(u) - ex_j(v))^2`,
   giving the unconditional maximum principle `lap_j(u) ≤ max_w lap_0(w) ≤ |V|^2 = 2 * C`
   for `C = |V|^2 / 2 ≥ 0`.
3. Starting from a unit mass `w_t = 1_{v_0}` at a vertex `v_0` with `deg_t(v_0) = 2 + 2^t * a > 2`
   and propagating `w_{j+1}({u, v}) = (w_j(u) + w_j(v)) / 2`, we have `0 ≤ w_j ≤ 1` (hence
   `M_j = ∑_u w_j(u) ≤ |V(X_j)|`), `M_j > 0` (via a persistent triangle of positive weight
   spawned from `deg_t(v_0) ≥ 3`), and for `h_j = (∑_u w_j(u) ex_j(u)) / M_j`:
     `2 * M_{j+1} = (2 + 2^j * h_j) * M_j`,
     `2 * M_{j+1} * (h_j - h_{j+1}) = -2^j * ∑_u w_j(u) (ex_j(u) - h_j)^2 + (1/2) * ∑_u w_j(u) lap_j(u) ≤ C * M_j`.
   Cancelling `M_j > 0` gives `(h_j - h_{j+1}) * (2 + 2^j * h_j) ≤ C`.
-/

namespace GrahamTreeR2H1R1H2

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

private def iterStep (X : Σ V : Type, SimpleGraph V) : ℕ → Σ V : Type, SimpleGraph V
  | 0 => X
  | k + 1 => lineStep (iterStep X k)

private lemma iterStep_eq_iterate (X : Σ V : Type, SimpleGraph V) :
    ∀ k : ℕ, iterStep X k = lineStep^[k] X
  | 0 => rfl
  | k + 1 => by
    rw [iterStep, iterStep_eq_iterate X k, Function.iterate_succ_apply']

private instance iterStep_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    ∀ k : ℕ, Finite (iterStep X k).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
    have : Finite (iterStep X k).1 := iterStep_finite X k
    change Finite (iterStep X k).2.edgeSet
    infer_instance

private noncomputable instance iterStep_fintype (X : Σ V : Type, SimpleGraph V) [Finite X.1] (k : ℕ) :
    Fintype (iterStep X k).1 :=
  Fintype.ofFinite _

private lemma toFinset_eq_of_fintype {α : Type} (s : Set α) (i1 i2 : Fintype s) :
    @Set.toFinset α s i1 = @Set.toFinset α s i2 := by
  cases Subsingleton.elim i1 i2
  rfl

private lemma natCard_neighborSet_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, ← G.card_neighborSet_eq_degree]

private lemma edgeSum_real {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    (g : G.edgeSet → ℝ) (f : V → V → ℝ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u, v), a⟩ = f u v + f v u) :
    ∑ e : G.edgeSet, g e = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
  let p : G.Dart → ℝ := fun d => f d.fst d.snd
  let q : G.Dart → G.edgeSet := fun d => ⟨d.edge, d.edge_mem⟩
  have h1 : ∑ e : G.edgeSet, g e = ∑ d : G.Dart, p d := by
    rw [← Finset.sum_fiberwise univ q p]
    refine Finset.sum_congr rfl ?_
    rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      let d1 : G.Dart := ⟨(u, v), huv⟩
      let d2 : G.Dart := ⟨(v, u), huv.symm⟩
      have hd12 : d1 ≠ d2 := by
        intro heq
        have := congrArg (fun d : G.Dart => d.fst) heq
        exact huv.ne this
      have hfib : univ.filter (fun d : G.Dart => q d = ⟨s(u, v), huv⟩) = {d1, d2} := by
        ext d
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, q]
        constructor
        · intro hed
          have hval : s(d.fst, d.snd) = s(u, v) := congrArg Subtype.val hed
          rcases Sym2.eq_iff.mp hval with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · left
            exact Dart.ext _ _ (Prod.ext h1' h2')
          · right
            exact Dart.ext _ _ (Prod.ext h1' h2')
        · rintro (rfl | rfl)
          · rfl
          · exact Subtype.ext Sym2.eq_swap
      rw [hfib, sum_pair hd12]
      exact h u v huv
  have h2 : ∑ d : G.Dart, p d = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
    rw [← Finset.sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_bij (fun d _ => d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [G.mem_neighborFinset, ← hd]
      exact d.adj
    · intro d1 hd1 d2 hd2 hsnd
      simp only [mem_filter, mem_univ, true_and] at hd1 hd2
      exact Dart.ext _ _ (Prod.ext (hd1.trans hd2.symm) hsnd)
    · intro v hv
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      exact ⟨⟨(u, v), huv⟩, by simp, rfl⟩
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      simp [p, hd]
  exact h1.trans h2

private lemma lineGraph_neighborFinset_sum {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) (f : G.edgeSet → ℝ) :
    ∑ e' ∈ G.lineGraph.neighborFinset ⟨s(u, v), huv⟩, f e' =
      (∑ w ∈ (G.neighborFinset u).erase v,
        if hw : G.Adj u w then f ⟨s(u, w), hw⟩ else 0) +
      (∑ z ∈ (G.neighborFinset v).erase u,
        if hz : G.Adj v z then f ⟨s(v, z), hz⟩ else 0) := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  let A : Finset G.edgeSet :=
    ((G.neighborFinset u).erase v).attach.image fun w =>
      ⟨s(u, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w.1).mp (mem_of_mem_erase w.2))⟩
  let B : Finset G.edgeSet :=
    ((G.neighborFinset v).erase u).attach.image fun z =>
      ⟨s(v, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v z.1).mp (mem_of_mem_erase z.2))⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, mem_image, mem_attach, true_and, Subtype.exists] at hxA hxB
    rcases hxA with ⟨w, hw, rfl⟩
    rcases hxB with ⟨z, hz, heq⟩
    have hse : s(v, z) = s(u, w) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hse with ⟨hvu, _⟩ | ⟨hv, _⟩
    · exact huv.ne hvu.symm
    · exact (mem_erase.mp hw).1 hv.symm
  have hunion : G.lineGraph.neighborFinset e = A ∪ B := by
    ext x
    rw [mem_union, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, t, ht1, ht2⟩
      rcases Sym2.mem_iff.mp ht1 with htu | htv
      · left
        rw [htu] at ht2
        rcases x with ⟨xe, hxe⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp ht2
        have huw : G.Adj u w := hxe
        have hwv : w ≠ v := by
          intro hEq
          subst hEq
          exact hne rfl
        have hwmem : w ∈ (G.neighborFinset u).erase v :=
          mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huw⟩
        exact mem_image.mpr ⟨⟨w, hwmem⟩, mem_attach _ _, rfl⟩
      · right
        rw [htv] at ht2
        rcases x with ⟨xe, hxe⟩
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp ht2
        have hvz : G.Adj v z := hxe
        have hzu : z ≠ u := by
          intro hEq
          subst hEq
          apply hne
          exact Subtype.ext Sym2.eq_swap
        have hzmem : z ∈ (G.neighborFinset v).erase u :=
          mem_erase.mpr ⟨hzu, (G.mem_neighborFinset v z).mpr hvz⟩
        exact mem_image.mpr ⟨⟨z, hzmem⟩, mem_attach _ _, rfl⟩
    · intro hx
      rcases hx with hxA | hxB
      · simp only [A, mem_image, mem_attach, true_and, Subtype.exists] at hxA
        rcases hxA with ⟨w, hw, rfl⟩
        refine ⟨?_, u, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
        intro heq
        have hse : s(u, v) = s(u, w) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hse with ⟨_, hvw⟩ | ⟨_, hvu⟩
        · exact (mem_erase.mp hw).1 hvw.symm
        · exact huv.ne hvu.symm
      · simp only [B, mem_image, mem_attach, true_and, Subtype.exists] at hxB
        rcases hxB with ⟨z, hz, rfl⟩
        refine ⟨?_, v, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
        intro heq
        have hse : s(u, v) = s(v, z) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hse with ⟨huv', _⟩ | ⟨huz, _⟩
        · exact huv.ne huv'
        · exact (mem_erase.mp hz).1 huz.symm
  have hsumA : ∑ x ∈ A, f x =
      ∑ w ∈ (G.neighborFinset u).erase v, if hw : G.Adj u w then f ⟨s(u, w), hw⟩ else 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((G.neighborFinset u).erase v)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : G.Adj u w.1 := (G.mem_neighborFinset u w.1).mp (mem_of_mem_erase w.2)
      simp [hw]
    · intro w1 _ w2 _ heq
      have hse : s(u, w1.1) = s(u, w2.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, h12⟩ | ⟨_, hw1u⟩
      · exact Subtype.ext h12
      · exfalso
        have huw1 : G.Adj u w1.1 := (G.mem_neighborFinset u w1.1).mp (mem_of_mem_erase w1.2)
        exact huw1.ne hw1u.symm
  have hsumB : ∑ x ∈ B, f x =
      ∑ z ∈ (G.neighborFinset v).erase u, if hz : G.Adj v z then f ⟨s(v, z), hz⟩ else 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((G.neighborFinset v).erase u)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : G.Adj v z.1 := (G.mem_neighborFinset v z.1).mp (mem_of_mem_erase z.2)
      simp [hz]
    · intro z1 _ z2 _ heq
      have hse : s(v, z1.1) = s(v, z2.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, h12⟩ | ⟨_, hz1v⟩
      · exact Subtype.ext h12
      · exfalso
        have hvz1 : G.Adj v z1.1 := (G.mem_neighborFinset v z1.1).mp (mem_of_mem_erase z1.2)
        exact hvz1.ne hz1v.symm
  rw [hunion, Finset.sum_union hdisj, hsumA, hsumB]

private lemma lineGraph_degree_real {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u, v), huv⟩ : ℝ) = (G.degree u : ℝ) + (G.degree v : ℝ) - 2 := by
  have hsum := lineGraph_neighborFinset_sum G huv (fun _ => (1 : ℝ))
  simp only [dite_eq_ite] at hsum
  have hL : ∑ _e' ∈ G.lineGraph.neighborFinset ⟨s(u, v), huv⟩, (1 : ℝ) =
      (G.lineGraph.degree ⟨s(u, v), huv⟩ : ℝ) := by
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hA : (∑ w ∈ (G.neighborFinset u).erase v, if G.Adj u w then (1 : ℝ) else 0) =
      (G.degree u : ℝ) - 1 := by
    have hcongr : (∑ w ∈ (G.neighborFinset u).erase v, if G.Adj u w then (1 : ℝ) else 0) =
        ∑ _w ∈ (G.neighborFinset u).erase v, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [if_pos ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw))]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree]
    rw [Nat.cast_sub (by simpa [G.card_neighborFinset_eq_degree] using hpos), Nat.cast_one]
  have hB : (∑ z ∈ (G.neighborFinset v).erase u, if G.Adj v z then (1 : ℝ) else 0) =
      (G.degree v : ℝ) - 1 := by
    have hcongr : (∑ z ∈ (G.neighborFinset v).erase u, if G.Adj v z then (1 : ℝ) else 0) =
        ∑ _z ∈ (G.neighborFinset v).erase u, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_pos ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz))]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hpos : 1 ≤ (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, hu⟩
    rw [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
    rw [Nat.cast_sub (by simpa [G.card_neighborFinset_eq_degree] using hpos), Nat.cast_one]
  linarith

private noncomputable def degAt (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  (Nat.card ((iterStep X j).2.neighborSet u) : ℝ)

private noncomputable def exAt (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  (degAt X j u - 2) / (2 : ℝ) ^ j

private noncomputable def lapAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  ∑ v ∈ (iterStep X j).2.neighborFinset u, (exAt X j u - exAt X j v)

private lemma degAt_eq_ex (X : Σ V : Type, SimpleGraph V) (j : ℕ) (u : (iterStep X j).1) :
    degAt X j u = 2 + (2 : ℝ) ^ j * exAt X j u := by
  unfold exAt
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma exAt_succ (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (huv : (iterStep X j).2.Adj u v) :
    exAt X (j + 1) ⟨s(u, v), huv⟩ = (exAt X j u + exAt X j v) / 2 := by
  have hdeg : degAt X (j + 1) ⟨s(u, v), huv⟩ = degAt X j u + degAt X j v - 2 := by
    unfold degAt
    change (Nat.card ((iterStep X j).2.lineGraph.neighborSet ⟨s(u, v), huv⟩) : ℝ) = _
    rw [natCard_neighborSet_eq_degree, natCard_neighborSet_eq_degree,
      natCard_neighborSet_eq_degree]
    exact lineGraph_degree_real (iterStep X j).2 huv
  unfold exAt
  rw [hdeg, pow_succ]
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma lapAt_succ_le (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (huv : (iterStep X j).2.Adj u v) :
    lapAt X (j + 1) ⟨s(u, v), huv⟩ ≤ (lapAt X j u + lapAt X j v) / 2 := by
  let G := (iterStep X j).2
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hlap : lapAt X (j + 1) e =
      ∑ e' ∈ G.lineGraph.neighborFinset e, (exAt X (j + 1) e - exAt X (j + 1) e') := by
    unfold lapAt
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    exact toFinset_eq_of_fintype _ _ _
  rw [hlap, lineGraph_neighborFinset_sum G huv]
  have hA :
      (∑ w ∈ (G.neighborFinset u).erase v,
        if hw : G.Adj u w then exAt X (j + 1) e - exAt X (j + 1) ⟨s(u, w), hw⟩ else 0) =
      (degAt X j u * (exAt X j v - exAt X j u) + lapAt X j u) / 2 := by
    have hterm :
        (∑ w ∈ (G.neighborFinset u).erase v,
          if hw : G.Adj u w then exAt X (j + 1) e - exAt X (j + 1) ⟨s(u, w), hw⟩ else 0) =
        ∑ w ∈ (G.neighborFinset u).erase v, (exAt X j v - exAt X j w) / 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
      rw [dif_pos huw, exAt_succ X j huv, exAt_succ X j huw]
      ring
    rw [hterm]
    have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hadd :
        (∑ w ∈ (G.neighborFinset u).erase v, (exAt X j v - exAt X j w) / 2) =
        ∑ w ∈ G.neighborFinset u, (exAt X j v - exAt X j w) / 2 := by
      rw [← Finset.add_sum_erase _ _ hvmem]
      simp
    rw [hadd, ← Finset.sum_div]
    congr 1
    have hsplit :
        (∑ w ∈ G.neighborFinset u, (exAt X j v - exAt X j w)) =
        (∑ _w ∈ G.neighborFinset u, (exAt X j v - exAt X j u)) +
        ∑ w ∈ G.neighborFinset u, (exAt X j u - exAt X j w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdeg_u : (G.degree u : ℝ) = degAt X j u := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlap_u : (∑ w ∈ G.neighborFinset u, (exAt X j u - exAt X j w)) = lapAt X j u := rfl
    rw [hdeg_u, hlap_u]
  have hB :
      (∑ z ∈ (G.neighborFinset v).erase u,
        if hz : G.Adj v z then exAt X (j + 1) e - exAt X (j + 1) ⟨s(v, z), hz⟩ else 0) =
      (degAt X j v * (exAt X j u - exAt X j v) + lapAt X j v) / 2 := by
    have hterm :
        (∑ z ∈ (G.neighborFinset v).erase u,
          if hz : G.Adj v z then exAt X (j + 1) e - exAt X (j + 1) ⟨s(v, z), hz⟩ else 0) =
        ∑ z ∈ (G.neighborFinset v).erase u, (exAt X j u - exAt X j z) / 2 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (mem_of_mem_erase hz)
      rw [dif_pos hvz, exAt_succ X j huv, exAt_succ X j hvz]
      ring
    rw [hterm]
    have humem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hadd :
        (∑ z ∈ (G.neighborFinset v).erase u, (exAt X j u - exAt X j z) / 2) =
        ∑ z ∈ G.neighborFinset v, (exAt X j u - exAt X j z) / 2 := by
      rw [← Finset.add_sum_erase _ _ humem]
      simp
    rw [hadd, ← Finset.sum_div]
    congr 1
    have hsplit :
        (∑ z ∈ G.neighborFinset v, (exAt X j u - exAt X j z)) =
        (∑ _z ∈ G.neighborFinset v, (exAt X j u - exAt X j v)) +
        ∑ z ∈ G.neighborFinset v, (exAt X j v - exAt X j z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdeg_v : (G.degree v : ℝ) = degAt X j v := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlap_v : (∑ z ∈ G.neighborFinset v, (exAt X j v - exAt X j z)) = lapAt X j v := rfl
    rw [hdeg_v, hlap_v]
  rw [hA, hB, degAt_eq_ex X j u, degAt_eq_ex X j v]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  have hsq : (0 : ℝ) ≤ (2 : ℝ) ^ j * (exAt X j u - exAt X j v) ^ 2 :=
    mul_nonneg hpow (sq_nonneg _)
  linarith

private lemma lapAt_le_bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ j : ℕ, ∀ u : (iterStep ⟨V, G⟩ j).1, lapAt ⟨V, G⟩ j u ≤ (Fintype.card V : ℝ) ^ 2 := by
  intro j
  induction j with
  | zero =>
    change ∀ u : V, lapAt ⟨V, G⟩ 0 u ≤ (Fintype.card V : ℝ) ^ 2
    intro u
    have hlap : lapAt ⟨V, G⟩ 0 u =
        ∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - (G.degree v : ℝ)) := by
      unfold lapAt exAt degAt
      refine Finset.sum_congr ?_ fun v _ => ?_
      · exact toFinset_eq_of_fintype _ _ _
      · change ((Nat.card (G.neighborSet u) : ℝ) - 2) / 2 ^ 0 -
          ((Nat.card (G.neighborSet (v : V)) : ℝ) - 2) / 2 ^ 0 = _
        rw [natCard_neighborSet_eq_degree G u, natCard_neighborSet_eq_degree G (v : V)]
        ring
    rw [hlap]
    have hle1 : (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - (G.degree v : ℝ))) ≤
        ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hv : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
      linarith
    have hdeg_le : (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) := by
      have h1 : G.degree u ≤ Fintype.card V := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_univ _
      exact_mod_cast h1
    have hdeg0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at hle1
    nlinarith
  | succ j ih =>
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := lapAt_succ_le ⟨V, G⟩ j (u := u) (v := v) he
      linarith [ih u, ih v]

private noncomputable def wt (X : Σ V : Type, SimpleGraph V) (t : ℕ)
    (v₀ : (iterStep X t).1) : (d : ℕ) → (iterStep X (t + d)).1 → ℝ
  | 0 => fun u => if u = v₀ then 1 else 0
  | d + 1 => fun e =>
      Sym2.lift ⟨fun u v => (wt X t v₀ d u + wt X t v₀ d v) / 2, fun _ _ => by ring⟩ e.1

private lemma wt_bounds (X : Σ V : Type, SimpleGraph V) (t : ℕ) (v₀ : (iterStep X t).1) :
    ∀ d : ℕ, ∀ u : (iterStep X (t + d)).1, 0 ≤ wt X t v₀ d u ∧ wt X t v₀ d u ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro u
    unfold wt
    split_ifs <;> constructor <;> norm_num
  | succ d ih =>
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change 0 ≤ (wt X t v₀ d u + wt X t v₀ d v) / 2 ∧
        (wt X t v₀ d u + wt X t v₀ d v) / 2 ≤ 1
      have hu := ih u
      have hv := ih v
      constructor <;> linarith

private lemma wt_triangle_pos (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (hdeg3 : 3 ≤ Nat.card ((iterStep X t).2.neighborSet v₀)) :
    ∀ d : ℕ, 1 ≤ d →
      ∃ a b c : (iterStep X (t + d)).1,
        (iterStep X (t + d)).2.Adj a b ∧
        (iterStep X (t + d)).2.Adj b c ∧
        (iterStep X (t + d)).2.Adj c a ∧
        0 < wt X t v₀ d a ∧ 0 < wt X t v₀ d b ∧ 0 < wt X t v₀ d c := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    let G := (iterStep X t).2
    have hcard : 3 ≤ (G.neighborFinset v₀).card := by
      rw [G.card_neighborFinset_eq_degree, ← natCard_neighborSet_eq_degree]
      exact hdeg3
    have h2lt : 2 < (G.neighborFinset v₀).card := by omega
    obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := Finset.two_lt_card.mp h2lt
    have ha1 : G.Adj v₀ u1 := (G.mem_neighborFinset v₀ u1).mp hu1
    have ha2 : G.Adj v₀ u2 := (G.mem_neighborFinset v₀ u2).mp hu2
    have ha3 : G.Adj v₀ u3 := (G.mem_neighborFinset v₀ u3).mp hu3
    let e1 : (iterStep X (t + 1)).1 := ⟨s(v₀, u1), ha1⟩
    let e2 : (iterStep X (t + 1)).1 := ⟨s(v₀, u2), ha2⟩
    let e3 : (iterStep X (t + 1)).1 := ⟨s(v₀, u3), ha3⟩
    have hadj : ∀ {x y : (iterStep X t).1} (hx : G.Adj v₀ x) (hy : G.Adj v₀ y), x ≠ y →
        G.lineGraph.Adj ⟨s(v₀, x), hx⟩ ⟨s(v₀, y), hy⟩ := by
      intro x y hx hy hxy
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, v₀, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
      intro heq
      have hse : s(v₀, x) = s(v₀, y) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, hxy'⟩ | ⟨_, hxv⟩
      · exact hxy hxy'
      · exact hx.ne hxv.symm
    have hpos : ∀ {x : (iterStep X t).1} (hx : G.Adj v₀ x),
        0 < wt X t v₀ 1 ⟨s(v₀, x), hx⟩ := by
      intro x hx
      change 0 < ((if v₀ = v₀ then (1 : ℝ) else 0) + (if x = v₀ then 1 else 0)) / 2
      have hxv : x ≠ v₀ := hx.ne.symm
      simp [hxv]
    exact ⟨e1, e2, e3, hadj ha1 ha2 h12, hadj ha2 ha3 h23, hadj ha3 ha1 h13.symm,
      hpos ha1, hpos ha2, hpos ha3⟩
  | succ d _ ih =>
    obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := ih
    let e1 : (iterStep X (t + (d + 1))).1 := ⟨s(a, b), hab⟩
    let e2 : (iterStep X (t + (d + 1))).1 := ⟨s(b, c), hbc⟩
    let e3 : (iterStep X (t + (d + 1))).1 := ⟨s(c, a), hca⟩
    have h12 : (iterStep X (t + (d + 1))).2.Adj e1 e2 := by
      change (iterStep X (t + d)).2.lineGraph.Adj ⟨s(a, b), hab⟩ ⟨s(b, c), hbc⟩
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, b, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
      intro heq
      have hse : s(a, b) = s(b, c) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨hab', _⟩ | ⟨hac', _⟩
      · exact hab.ne hab'
      · exact hca.ne hac'.symm
    have h23 : (iterStep X (t + (d + 1))).2.Adj e2 e3 := by
      change (iterStep X (t + d)).2.lineGraph.Adj ⟨s(b, c), hbc⟩ ⟨s(c, a), hca⟩
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, c, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
      intro heq
      have hse : s(b, c) = s(c, a) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨hbc', _⟩ | ⟨hba', _⟩
      · exact hbc.ne hbc'
      · exact hab.ne hba'.symm
    have h31 : (iterStep X (t + (d + 1))).2.Adj e3 e1 := by
      change (iterStep X (t + d)).2.lineGraph.Adj ⟨s(c, a), hca⟩ ⟨s(a, b), hab⟩
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, a, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
      intro heq
      have hse : s(c, a) = s(a, b) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨hca', _⟩ | ⟨hcb', _⟩
      · exact hca.ne hca'
      · exact hbc.ne hcb'.symm
    refine ⟨e1, e2, e3, h12, h23, h31, ?_, ?_, ?_⟩
    · change 0 < (wt X t v₀ d a + wt X t v₀ d b) / 2; linarith
    · change 0 < (wt X t v₀ d b + wt X t v₀ d c) / 2; linarith
    · change 0 < (wt X t v₀ d c + wt X t v₀ d a) / 2; linarith

private noncomputable def massAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) : ℝ :=
  ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u

private noncomputable def meanExAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) : ℝ :=
  (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) / massAt X t v₀ d

private lemma massAt_zero (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) :
    massAt X t v₀ 0 = 1 := by
  unfold massAt wt
  simp

private lemma meanExAt_zero (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) :
    meanExAt X t v₀ 0 = exAt X t v₀ := by
  unfold meanExAt
  rw [massAt_zero, div_one]
  unfold wt
  simp

private lemma massAt_pos (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (hdeg3 : 3 ≤ Nat.card ((iterStep X t).2.neighborSet v₀)) :
    ∀ d : ℕ, 0 < massAt X t v₀ d
  | 0 => by rw [massAt_zero]; norm_num
  | d + 1 => by
    obtain ⟨a, _, _, _, _, _, ha, _, _⟩ := wt_triangle_pos X t v₀ hdeg3 (d + 1) (Nat.succ_pos d)
    unfold massAt
    have hle : wt X t v₀ (d + 1) a ≤ ∑ u : (iterStep X (t + (d + 1))).1, wt X t v₀ (d + 1) u :=
      Finset.single_le_sum (fun u _ => (wt_bounds X t v₀ (d + 1) u).1) (Finset.mem_univ a)
    exact lt_of_lt_of_le ha hle

private lemma massAt_le_card (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) :
    massAt X t v₀ d ≤ (Nat.card (iterStep X (t + d)).1 : ℝ) := by
  unfold massAt
  calc
    ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u
        ≤ ∑ _u : (iterStep X (t + d)).1, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => (wt_bounds X t v₀ d u).2
    _ = (Fintype.card (iterStep X (t + d)).1 : ℝ) := by simp
    _ = (Nat.card (iterStep X (t + d)).1 : ℝ) := by rw [Nat.card_eq_fintype_card]

private lemma two_mul_massAt_succ (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (hdeg3 : 3 ≤ Nat.card ((iterStep X t).2.neighborSet v₀)) (d : ℕ) :
    2 * massAt X t v₀ (d + 1) =
      (2 + (2 : ℝ) ^ (t + d) * meanExAt X t v₀ d) * massAt X t v₀ d := by
  let G := (iterStep X (t + d)).2
  have hMpos : massAt X t v₀ d ≠ 0 := (massAt_pos X t v₀ hdeg3 d).ne'
  have hsum : 2 * massAt X t v₀ (d + 1) =
      ∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u := by
    unfold massAt
    rw [Finset.mul_sum]
    have hedge := @edgeSum_real _ _ G (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * wt X t v₀ (d + 1) e)
      (fun u _ => wt X t v₀ d u) (fun u v huv => by
        change 2 * ((wt X t v₀ d u + wt X t v₀ d v) / 2) = wt X t v₀ d u + wt X t v₀ d v
        ring)
    refine hedge.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    congr 1
    unfold degAt
    rw [natCard_neighborSet_eq_degree]
  rw [hsum]
  have hmean : (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) =
      meanExAt X t v₀ d * massAt X t v₀ d := by
    unfold meanExAt
    exact (div_mul_cancel₀ _ hMpos).symm
  have hexp :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u) =
      2 * massAt X t v₀ d + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) := by
    unfold massAt
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  rw [hexp, hmean]
  ring

private lemma drop_step_bound {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (v₀ : (iterStep ⟨V, G⟩ t).1)
    (hdeg3 : 3 ≤ Nat.card ((iterStep ⟨V, G⟩ t).2.neighborSet v₀)) (d : ℕ) :
    (meanExAt ⟨V, G⟩ t v₀ d - meanExAt ⟨V, G⟩ t v₀ (d + 1)) *
      (2 + (2 : ℝ) ^ (t + d) * meanExAt ⟨V, G⟩ t v₀ d) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  let X : Σ W : Type, SimpleGraph W := ⟨V, G⟩
  let H := (iterStep X (t + d)).2
  let M0 := massAt X t v₀ d
  let M1 := massAt X t v₀ (d + 1)
  let h0 := meanExAt X t v₀ d
  let h1 := meanExAt X t v₀ (d + 1)
  have hM0pos : 0 < M0 := massAt_pos X t v₀ hdeg3 d
  have hM1pos : 0 < M1 := massAt_pos X t v₀ hdeg3 (d + 1)
  have h2M1 : 2 * M1 = (2 + (2 : ℝ) ^ (t + d) * h0) * M0 :=
    two_mul_massAt_succ X t v₀ hdeg3 d
  have hM1h1 : 2 * M1 * h1 =
      2 * ∑ e : (iterStep X (t + (d + 1))).1, wt X t v₀ (d + 1) e * exAt X (t + (d + 1)) e := by
    have hdef : M1 * h1 =
        ∑ e : (iterStep X (t + (d + 1))).1, wt X t v₀ (d + 1) e * exAt X (t + (d + 1)) e := by
      dsimp only [M1, h1, meanExAt]
      exact mul_div_cancel₀ _ hM1pos.ne'
    linarith
  have hnext :
      2 * M1 * h1 =
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u * exAt X (t + d) u) -
      (1 / 2 : ℝ) * ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * lapAt X (t + d) u := by
    rw [hM1h1, Finset.mul_sum]
    have hedge := @edgeSum_real _ _ H (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * (wt X t v₀ (d + 1) e * exAt X (t + (d + 1)) e))
      (fun u v => wt X t v₀ d u * (exAt X (t + d) u + exAt X (t + d) v) / 2)
      (fun u v huv => by
        have hstep : exAt X (t + (d + 1)) ⟨s(u, v), huv⟩ =
            (exAt X (t + d) u + exAt X (t + d) v) / 2 :=
          exAt_succ X (t + d) huv
        change 2 * (((wt X t v₀ d u + wt X t v₀ d v) / 2) *
          exAt X (t + (d + 1)) ⟨s(u, v), huv⟩) = _
        rw [hstep]
        ring)
    refine hedge.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner :
        (∑ v ∈ H.neighborFinset u,
          wt X t v₀ d u * (exAt X (t + d) u + exAt X (t + d) v) / 2) =
        (∑ _v ∈ H.neighborFinset u, wt X t v₀ d u * exAt X (t + d) u) -
        (1 / 2 : ℝ) * (wt X t v₀ d u *
          ∑ v ∈ H.neighborFinset u, (exAt X (t + d) u - exAt X (t + d) v)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hinner, Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree]
    have hdu : (H.degree u : ℝ) = degAt X (t + d) u := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlu : (∑ v ∈ H.neighborFinset u, (exAt X (t + d) u - exAt X (t + d) v)) =
        lapAt X (t + d) u := rfl
    rw [hdu, hlu]
    ring
  have hM0_sum : (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u) = M0 := rfl
  have hM0h0 : (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) = M0 * h0 := by
    dsimp only [M0, h0, meanExAt]
    exact (mul_div_cancel₀ _ hM0pos.ne').symm
  have hvar :
      0 ≤ ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u - h0) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (wt_bounds X t v₀ d u).1 (sq_nonneg _)
  have hvar_eq :
      (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u - h0) ^ 2) =
      (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2 := by
    have hexp :
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u - h0) ^ 2) =
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) -
        2 * h0 * (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) +
        h0 ^ 2 * (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hexp, hM0h0, hM0_sum]
    ring
  have hdeg_ex :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u * exAt X (t + d) u) =
      2 * (M0 * h0) + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) := by
    rw [← hM0h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  have hlap_sum :
      (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * lapAt X (t + d) u) ≤
      (Fintype.card V : ℝ) ^ 2 * M0 := by
    rw [← hM0_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_comm ((Fintype.card V : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (lapAt_le_bound G (t + d) u) (wt_bounds X t v₀ d u).1
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (t + d) := by positivity
  have hmul :
      (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) * M0 ≤ ((Fintype.card V : ℝ) ^ 2 / 2) * M0 := by
    have hdiff : (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) * M0 = 2 * M1 * h0 - 2 * M1 * h1 := by
      rw [h2M1]
      ring
    rw [hdiff, hnext, hdeg_ex]
    have h2M1h0 : 2 * M1 * h0 = 2 * (M0 * h0) + (2 : ℝ) ^ (t + d) * (M0 * h0 ^ 2) := by
      rw [h2M1]
      ring
    rw [h2M1h0]
    have hvar_mul : 0 ≤ (2 : ℝ) ^ (t + d) *
        ((∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2) :=
      mul_nonneg hpow0 (hvar_eq ▸ hvar)
    linarith
  exact le_of_mul_le_mul_right hmul hM0pos

private lemma main_proof :
    OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1.H2 := by
  intro V _ G _
  refine ⟨(Fintype.card V : ℝ) ^ 2 / 2, by positivity, ?_⟩
  intro t X_def v a ha hv
  let X : Σ W : Type, SimpleGraph W := ⟨V, G⟩
  have hEq : iterStep X t = lineStep^[t] X := iterStep_eq_iterate X t
  let v₀ : (iterStep X t).1 := cast (congrArg Sigma.fst hEq.symm) v
  have hv₀_deg : degAt X t v₀ = 2 + (2 : ℝ) ^ t * a := by
    unfold degAt
    have hcast : Nat.card ((iterStep X t).2.neighborSet v₀) =
        Nat.card ((lineStep^[t] X).2.neighborSet v) := by
      have : ∀ (Y Z : Σ W : Type, SimpleGraph W) (hYZ : Y = Z) (w : Z.1),
          Nat.card (Y.2.neighborSet (cast (congrArg Sigma.fst hYZ.symm) w)) =
            Nat.card (Z.2.neighborSet w) := by
        rintro Y _ rfl w
        rfl
      exact this (iterStep X t) (lineStep^[t] X) hEq v
    rw [hcast]
    exact hv
  have hdeg3 : 3 ≤ Nat.card ((iterStep X t).2.neighborSet v₀) := by
    have hgt : (2 : ℝ) < (Nat.card ((iterStep X t).2.neighborSet v₀) : ℝ) := by
      have hpa : (0 : ℝ) < (2 : ℝ) ^ t * a := mul_pos (by positivity) ha
      unfold degAt at hv₀_deg
      linarith [hv₀_deg]
    have h2lt : 2 < Nat.card ((iterStep X t).2.neighborSet v₀) := by exact_mod_cast hgt
    omega
  let M : ℕ → ℝ := fun j => if t ≤ j then massAt X t v₀ (j - t) else 0
  let h : ℕ → ℝ := fun j => if t ≤ j then meanExAt X t v₀ (j - t) else 0
  refine ⟨M, h, ?_, ?_, ?_⟩
  · simp [M, massAt_zero]
  · simp only [h, le_refl, ↓reduceIte, Nat.sub_self, meanExAt_zero]
    unfold exAt
    rw [hv₀_deg]
    have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
    field_simp [h2]
    ring
  · intro j hj
    let d := j - t
    have hjd : t + d = j := by omega
    have hjd1 : j + 1 - t = d + 1 := by omega
    have hj1 : t ≤ j + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [M, hj, ↓reduceIte]
      have hcard : Nat.card (iterStep X (t + d)).1 = lineSeq X j := by
        unfold lineSeq
        rw [hjd, iterStep_eq_iterate]
      rw [← hcard]
      exact massAt_le_card X t v₀ d
    · simp only [M, h, hj, hj1, ↓reduceIte, hjd1]
      have hstep := two_mul_massAt_succ X t v₀ hdeg3 d
      simpa [hjd] using hstep
    · simp only [h, hj, hj1, ↓reduceIte, hjd1]
      have hdrop := drop_step_bound G t v₀ hdeg3 d
      simpa [hjd] using hdrop

end GrahamTreeR2H1R1H2

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1.H2 :=
  GrahamTreeR2H1R1H2.main_proof
