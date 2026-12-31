import OMAReductions.R_mo_490051_R1_H2_R1

-- Reduction mo-490051.R1.H2.R1.H1.R2 of step mo-490051.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
Fix a triple W. Let D consist of the members disjoint from W and
let M be its largest member. We prove the desired inequality whenever
some triple has no chain of three nonempty members in D.

In a counterexample, a weighted sum with one point of W counted twice
forces at least two distinct singleton extensions at M. If one is
missing, two more weightings give lower bounds on the total size of
members of D omitting each outside point of M and on their total excess
above size 36.

Otherwise M has all eight traces. Suppose D has no such chain.
Distinct nonempty members of D then have union M. Call a part thin
if its traces are empty, one singleton and W. With k thin parts, set
r = max 2 k. Give one outside point weight r and each point of W
weight 3r + 2. If there is a thin part, choose the outside point in
its complement in M. Otherwise choose it in a largest proper member
of D. The contribution at M covers the possible loss in D.

A remaining loss requires a part admitting all singleton traces.
Inside M it meets the disjoint complements of all thin parts.
For parts extending outside M, fix their difference with M.
The remaining intersections form a union-closed family. Counting
its pairs and triples by their unions bounds the total loss, which
is offset by the contributions from unions with the thin parts.

Finally, minimizing family size gives a bound on the deficit of some
point outside each member that can be removed while retaining a triple,
coverage and union closure.
-/

namespace OMA.R_mo_490051_R1_H2_R1_H1_R2

open Finset

-- Fiber decomposition adapted from @Draconna, reductions/mo-490051.R1.H2.R1.lean.
-- https://github.com/lefttosolve2/open-math-agents/pull/112499

variable {α : Type} [DecidableEq α]

private theorem local_double :
    ∀ a : Fin 3, ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ X ∈ G, ∀ Z ∈ G, X ∪ Z ∈ G) →
      (∀ j : Fin 3, ∅ ∈ G → {j} ∈ G → {a} ∈ G) →
      0 ≤ (∑ X ∈ G, ∑ i : Fin 3, (if i = a then (2 : ℤ) else 1) *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))) ∧
      0 ≤ (∑ X ∈ G, ∑ i : Fin 3, (if i = a then (2 : ℤ) else 1) *
        (if i ∈ X then (1 : ℤ) else -1)) := by
  intro a
  fin_cases a <;> decide +kernel

private theorem margin_negative (F : Finset (Finset α)) (x : α)
    (h : (∑ A ∈ F.filter (x ∈ ·), A.card) < ∑ A ∈ F.filter (x ∉ ·), (A.card + 1)) :
    (∑ A ∈ F, if x ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)) < 0 := by
  have hz : (∑ A ∈ F.filter (x ∈ ·), (A.card : ℤ)) <
      ∑ A ∈ F.filter (x ∉ ·), ((A.card : ℤ) + 1) := by exact_mod_cast h
  apply lt_of_eq_of_lt _ (sub_neg.mpr hz)
  simp only [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  by_cases hx : x ∈ A <;> simp [hx]

private theorem local_linear (w : Fin 3 → ℤ) (G : Finset (Finset (Fin 3))) (b : ℕ)
    (hc : 0 ≤ ∑ X ∈ G, ∑ i : Fin 3, w i *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1)))
    (hs : 0 ≤ ∑ X ∈ G, ∑ i : Fin 3, w i * (if i ∈ X then (1 : ℤ) else -1)) :
    0 ≤ ∑ X ∈ G, ∑ i : Fin 3, w i *
      (if i ∈ X then (X.card : ℤ) + b else -((X.card : ℤ) + b + 1)) := by
  apply le_of_le_of_eq (add_nonneg hc (mul_nonneg (Int.natCast_nonneg b) hs))
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun X _ => sum_congr rfl (fun i _ => ?_))
  by_cases hi : i ∈ X <;> simp [hi] <;> ring


private theorem decompose (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (fail : ∀ x : α, (∑ A ∈ F.filter (x ∈ ·), A.card) <
      ∑ A ∈ F.filter (x ∉ ·), (A.card + 1))
    (W : Finset α) (hW : W.card = 3) (hw : W ∈ F) :
    let e := (W.equivFinOfCardEq hW).symm
    let emb : Fin 3 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
    let P := F.image fun A => A \ W
    ∃ G : Finset α → Finset (Finset (Fin 3)),
      (∀ Y ∈ P, Disjoint Y W ∧ univ ∈ G Y ∧
        (∀ C ∈ G Y, ∀ D ∈ G Y, C ∪ D ∈ G Y) ∧
        (∀ C, C ∈ G Y ↔ Y ∪ C.map emb ∈ F)) ∧
      (∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0) ∧
      (∀ x ∉ W, (∑ Y ∈ P, if x ∈ Y then (∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * (Y.card : ℤ)
        else -((∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * ((Y.card : ℤ) + 1))) < 0) := by
  classical
  intro e emb P
  let tr (A : Finset α) := univ.filter fun i => emb i ∈ A
  have tr_map (A : Finset α) : (tr A).map emb = A ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2, (e i).property⟩
    · intro hx
      obtain ⟨ha, hw'⟩ := mem_inter.mp hx
      let i := e.symm ⟨x, hw'⟩
      have eq : emb i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hw'⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ ha⟩, eq⟩
  have tr_u (A D : Finset α) : tr (A ∪ D) = tr A ∪ tr D := by ext; simp [tr]
  have tr_w : tr W = univ := by
    ext i
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e i).property⟩⟩
  let fiber (Y : Finset α) := F.filter (fun A => A \ W = Y)
  let gs (Y : Finset α) := (fiber Y).image tr
  have facts (Y : Finset α) (hy : Y ∈ P) :
      (Disjoint Y W ∧ univ ∈ gs Y ∧
        (∀ C ∈ gs Y, ∀ D ∈ gs Y, C ∪ D ∈ gs Y) ∧
        (∀ C, C ∈ gs Y ↔ Y ∪ C.map emb ∈ F)) ∧
      Set.InjOn tr (↑(fiber Y) : Set (Finset α)) := by
    let fib := F.filter (fun A => A \ W = Y)
    let G := fib.image tr
    obtain ⟨A₀, h₀, he⟩ := mem_image.mp hy
    have dj : Disjoint Y W := by rw [← he]; exact sdiff_disjoint
    have top : univ ∈ G := by
      have mem : A₀ ∪ W ∈ fib := mem_filter.mpr ⟨closed A₀ h₀ W hw, by
        simp [union_sdiff_distrib, he]⟩
      exact mem_image.mpr ⟨A₀ ∪ W, mem, by simp [tr_u, tr_w]⟩
    have join : ∀ C ∈ G, ∀ D ∈ G, C ∪ D ∈ G := by
      intro C hC D hD
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hD
      obtain ⟨ha, aeq⟩ := mem_filter.mp hA
      obtain ⟨hx, xeq⟩ := mem_filter.mp hX
      have mem : A ∪ X ∈ fib := mem_filter.mpr ⟨closed A ha X hx, by
        rw [union_sdiff_distrib, aeq, xeq, union_idempotent]⟩
      exact mem_image.mpr ⟨A ∪ X, mem, tr_u A X⟩
    have recov (A) (hA : A ∈ fib) : Y ∪ (tr A).map emb = A := by
      rw [tr_map, ← (mem_filter.mp hA).2, sdiff_union_inter]
    have inj : Set.InjOn tr (↑fib : Set (Finset α)) := by
      intro A hA X hX eq
      exact (recov A hA).symm.trans (by rw [eq, recov X hX])
    have iff_mem (C : Finset (Fin 3)) : C ∈ G ↔ Y ∪ C.map emb ∈ F := by
      constructor
      · intro hC
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
        rw [recov A hA]
        exact (mem_filter.mp hA).1
      · intro hm
        refine mem_image.mpr ⟨Y ∪ C.map emb, mem_filter.mpr ⟨hm, ?_⟩, ?_⟩
        · ext x
          have hx : x ∈ Y → x ∉ W := fun h => disjoint_left.mp dj h
          have hx' : x ∈ C.map emb → x ∈ W := by
            intro h
            obtain ⟨j, _, rfl⟩ := mem_map.mp h
            exact (e j).property
          simp only [mem_sdiff, mem_union]
          tauto
        · ext i
          have hni : emb i ∉ Y := fun hi => disjoint_left.mp dj hi (e i).property
          simp [tr, hni]
    exact ⟨⟨dj, top, join, iff_mem⟩, inj⟩
  have total (Y A : Finset α) (hA : A ∈ fiber Y) : A.card = (tr A).card + Y.card := by
    have t := card_sdiff_add_card_inter A W
    rw [(mem_filter.mp hA).2, ← tr_map A, card_map] at t
    omega
  have grouped (x : α) :
      (∑ Y ∈ P, ∑ A ∈ fiber Y,
        if x ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)) < 0 := by
    unfold fiber
    rw [sum_fiberwise_of_maps_to (s := F) (t := P) (g := fun A => A \ W)
      (fun A hA => mem_image_of_mem _ hA)]
    exact margin_negative F x (fail x)
  refine ⟨gs, fun Y h => (facts Y h).1, ?_, ?_⟩
  · intro i
    apply lt_of_eq_of_lt _ (grouped (emb i))
    apply sum_congr rfl
    intro Y hY
    unfold gs
    rw [sum_image (facts Y hY).2]
    apply sum_congr rfl
    intro A hA
    simp [tr, total Y A hA]
  · intro x hx
    apply lt_of_eq_of_lt _ (grouped x)
    apply sum_congr rfl
    intro Y hY
    have ex (A) (ha : A ∈ fiber Y) : x ∈ A ↔ x ∈ Y := by
      rw [← (mem_filter.mp ha).2]
      simp [hx]
    unfold gs
    rw [sum_image (facts Y hY).2, card_image_of_injOn (facts Y hY).2]
    by_cases hit : x ∈ Y
    · rw [if_pos hit]
      calc
        _ = ∑ A ∈ fiber Y, ((tr A).card + (Y.card : ℤ)) := by simp [sum_add_distrib]
        _ = _ := sum_congr rfl (fun A h => by simp [ex A h, hit, total Y A h])
    · rw [if_neg hit]
      calc
        _ = ∑ A ∈ fiber Y, -((tr A).card + ((Y.card : ℤ) + 1)) := by
          simp [sum_neg_distrib, sum_add_distrib]
          ring
        _ = _ := sum_congr rfl (fun A h => by simp [ex A h, hit, total Y A h, add_assoc])
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
/-- One constant and one slope suffice for each of the trace sums.
We distinguish a thin trace family (empty, one singleton and top)
and a rich one (all three singletons). -/
private theorem tables :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ X ∈ G, ∀ Z ∈ G, X ∪ Z ∈ G) →
      let N : ℤ := G.card
      let H : ℤ := ∑ X ∈ G, (X.card : ℤ)
      let C : ℤ := ∑ X ∈ G, ∑ i : Fin 3,
        if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1)
      let S : ℤ := ∑ X ∈ G, ∑ i : Fin 3, if i ∈ X then (1 : ℤ) else -1
      let rich := ∀ i : Fin 3, {i} ∈ G
      let thin := G.card = 3 ∧ ∃ i : Fin 3, {i} ∈ G
      (∅ ∉ G → 0 ≤ C ∧ 0 ≤ S ∧ 0 ≤ 3*S - N ∧
         (rich → 3*C - H - N = -10 ∧ 3*S - N = 2 ∧ C = 3 ∧ S = 3) ∧
         (¬ rich → 0 ≤ 3*C - H - N)) ∧
      (∅ ∈ G →
         (rich → C = 0 ∧ S = 0 ∧ N = 8 ∧ H = 12) ∧
         (thin → C = 3 ∧ S = -1 ∧ N = 3 ∧ H = 4) ∧
         (¬ thin → 0 ≤ 3*C + H ∧ 0 ≤ 4*C + H ∧ 1 ≤ 3*S + N ∧ 1 ≤ 4*S + N) ∧
         (-20 ≤ 4*C - H - N ∧ -9 ≤ 4*S - N)) := by
  dsimp only
  decide +kernel

private theorem trace_affine (G : Finset (Finset (Fin 3))) (b : ℕ) (s : Finset (Fin 3)) :
    (∑ i ∈ s, ∑ X ∈ G,
      if i ∈ X then (X.card : ℤ) + b else -((X.card : ℤ) + b + 1)) =
    (∑ X ∈ G, ∑ i ∈ s, if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1)) +
    (∑ X ∈ G, ∑ i ∈ s, if i ∈ X then (1 : ℤ) else -1) * (b : ℤ) := by
  rw [sum_comm]
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl (fun X _ => sum_congr rfl (fun i _ => ?_))
  by_cases hi : i ∈ X <;> simp [hi]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
private theorem missing_table :
    ∀ a : Fin 3, ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ X ∈ G, ∀ Z ∈ G, X ∪ Z ∈ G) →
      (∅ ∈ G → {a} ∉ G) →
      let N : ℤ := G.card
      let H : ℤ := ∑ X ∈ G, (X.card : ℤ)
      let C : ℤ := ∑ X ∈ G, ∑ i : Fin 3, (if i = a then (3 : ℤ) else 12) *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))
      let S : ℤ := ∑ X ∈ G, ∑ i : Fin 3, (if i = a then (3 : ℤ) else 12) *
        (if i ∈ X then (1 : ℤ) else -1)
      (∅ ∉ G → 0 ≤ S - N ∧ 0 ≤ C - H - N + 2 * (S - N) ∧
        ((∀ i : Fin 3, {i} ∉ G) → 0 ≤ C - H - N)) ∧
      (∅ ∈ G → 0 ≤ C - H - N ∧ -6 ≤ S - N ∧ 0 ≤ S + N ∧
        ((∀ i : Fin 3, i ≠ a → {i} ∈ G) → 56 ≤ C + H ∧ 20 ≤ S + N)) := by
  intro a
  fin_cases a <;> dsimp only <;> decide +kernel

private theorem weighted_affine (G : Finset (Finset (Fin 3))) (b : ℕ) (w : Fin 3 → ℤ) :
    (∑ i : Fin 3, w i * ∑ X ∈ G,
      if i ∈ X then (X.card : ℤ) + b else -((X.card : ℤ) + b + 1)) =
    (∑ X ∈ G, ∑ i : Fin 3, w i * (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))) +
    (∑ X ∈ G, ∑ i : Fin 3, w i * (if i ∈ X then (1 : ℤ) else -1)) * (b : ℤ) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl (fun X _ => sum_congr rfl (fun i _ => ?_))
  by_cases hi : i ∈ X <;> simp [hi] <;> ring

omit [DecidableEq α] in
private theorem weighted_sum_negative (P : Finset (Finset α))
    (G : Finset α → Finset (Finset (Fin 3)))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0)
    (w : Fin 3 → ℤ) (hw : ∀ i, 0 < w i) :
    (∑ Y ∈ P, ∑ i : Fin 3, w i * ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0 := by
  rw [sum_comm]
  apply sum_neg _ univ_nonempty
  intro i _
  rw [← mul_sum]
  exact mul_neg_of_pos_of_neg (hw i) (bad i)

omit [DecidableEq α] in
/-- If a given singleton is always available whenever any singleton
is available over a member disjoint from the triple, double its weight. -/
private theorem forced (P D : Finset (Finset α)) (G : Finset α → Finset (Finset (Fin 3)))
    (regular : ∀ Y ∈ P, univ ∈ G Y ∧ (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y) ∧
      (∅ ∈ G Y ↔ Y ∈ D) ∧ ((∃ i : Fin 3, {i} ∈ G Y) → 2 ≤ Y.card))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0) (a : Fin 3) :
    ∃ Y ∈ D, (∃ i : Fin 3, {i} ∈ G Y) ∧ {a} ∉ G Y := by
  by_contra no
  let w (i : Fin 3) : ℤ := if i = a then 2 else 1
  apply (weighted_sum_negative P G bad w (by intro i; unfold w; split <;> decide)).not_ge
  apply sum_nonneg
  intro Y hY
  obtain ⟨top, join, emp, _⟩ := regular Y hY
  have ha : ∀ j : Fin 3, ∅ ∈ G Y → {j} ∈ G Y → {a} ∈ G Y :=
    fun j h0 hj => Classical.byContradiction fun hn => no ⟨Y, emp.mp h0, ⟨j, hj⟩, hn⟩
  obtain ⟨hc, hs⟩ := local_double a _ top join ha
  simp only [mul_sum]
  rw [sum_comm]
  exact local_linear w (G Y) _ hc hs


private theorem missing_arith (C S H N b : ℤ)
    (hb : 0 ≤ b) (hn : 0 ≤ N) (hh : 0 ≤ H) :
    (56 ≤ C + H ∧ 20 ≤ S + N → 20*b + 56 ≤ C + S*b + (H + N*b)) ∧
    (0 ≤ C - H - N → 0 ≤ S + N → 0 ≤ C + S*b + (H + N*b)) ∧
    (0 ≤ C - H - N → -6 ≤ S - N → -(6*b) ≤ C + S*b + -(H + N*(b+1))) ∧
    (0 ≤ S - N → (0 ≤ C - H - N ∨ (2 ≤ b ∧ 0 ≤ C - H - N + 2*(S-N))) →
      0 ≤ C + S*b + (H + N*b) ∧ 0 ≤ C + S*b + -(H + N*(b+1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨c,s⟩
    nlinarith
  · intro c s
    nlinarith
  · intro c s
    nlinarith
  · rintro s (c|⟨h,c⟩)
    · constructor <;> nlinarith
    · have := mul_nonneg (sub_nonneg.mpr h) s
      constructor <;> nlinarith

set_option maxHeartbeats 600000 in
/-- If one singleton is missing at the maximum outside member,
every point there must miss outside members of large total size. -/
private theorem many_misses
    (P D : Finset (Finset α)) (M : Finset α) (G : Finset α → Finset (Finset (Fin 3)))
    (hd : D ⊆ P) (hm : M ∈ D)
    (regular : ∀ Y ∈ P, univ ∈ G Y ∧ (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y) ∧
      (∅ ∈ G Y ↔ Y ∈ D) ∧ ((∃ i : Fin 3, {i} ∈ G Y) → 2 ≤ Y.card))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0)
    (badOut : ∀ x ∈ M, (∑ Y ∈ P, if x ∈ Y then (∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * (Y.card : ℤ)
        else -((∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * ((Y.card : ℤ) + 1))) < 0)
    (a : Fin 3) (absent : ∀ Y ∈ D, {a} ∉ G Y)
    (other : ∀ i : Fin 3, i ≠ a → {i} ∈ G M) (x : α) (hx : x ∈ M) :
    20 * M.card + 56 < 6 * ∑ Y ∈ D.filter (x ∉ ·), Y.card := by
  let w (i : Fin 3) : ℤ := if i = a then 3 else 12
  let v (Y : Finset α) : ℤ :=
    (∑ i : Fin 3, w i * ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
      else -((X.card : ℤ) + Y.card + 1)) +
    (if x ∈ Y then (∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * (Y.card : ℤ)
        else -((∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * ((Y.card : ℤ) + 1)))
  have hv : ∑ Y ∈ P, v Y < 0 := by
    unfold v
    rw [sum_add_distrib]
    exact add_neg (weighted_sum_negative P G bad w (by intro i; unfold w; split <;> decide))
      (badOut x hx)
  let L (Y : Finset α) : ℤ :=
    (if Y = M then 20 * (Y.card : ℤ) + 56 else 0) -
      (if Y ∈ D.filter (x ∉ ·) then 6 * (Y.card : ℤ) else 0)
  have le (Y) (hY : Y ∈ P) : L Y ≤ v Y := by
    obtain ⟨top, join, emp, size⟩ := regular Y hY
    have table := missing_table a (G Y) top join (fun h => absent Y (emp.mp h))
    let C : ℤ := ∑ X ∈ G Y, ∑ i : Fin 3, w i *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))
    let S : ℤ := ∑ X ∈ G Y, ∑ i : Fin 3, w i * (if i ∈ X then (1 : ℤ) else -1)
    obtain ⟨one,two,three,four⟩ := missing_arith C S (∑ X ∈ G Y, (X.card : ℤ)) (G Y).card
      Y.card (Int.natCast_nonneg _) (Int.natCast_nonneg _) (sum_nonneg fun _ _ => Int.natCast_nonneg _)
    unfold L v
    rw [weighted_affine]
    simp only [mem_filter]
    by_cases hdY : Y ∈ D
    · obtain ⟨c, d, e, f⟩ := table.2 (emp.mpr hdY)
      by_cases eq : Y = M
      · subst Y
        simp only [hx, not_true_eq_false, and_false, if_false, if_true, sub_zero]
        exact one (f other)
      · by_cases h : x ∈ Y
        · simp only [eq, h, not_true_eq_false, and_false, if_false, if_true, sub_zero]
          exact two c e
        · simp only [eq, h, hdY, not_false_eq_true, and_self, if_false, if_true, zero_sub]
          exact three c d
    · have eq : Y ≠ M := fun h => hdY (h.symm ▸ hm)
      obtain ⟨hs, hb, hc⟩ := table.1 (mt emp.mp hdY)
      simp only [eq, hdY, false_and, if_false, sub_zero]
      have both := four hs (by
        by_cases single : ∃ i : Fin 3, {i} ∈ G Y
        · exact Or.inr ⟨by exact_mod_cast size single, hb⟩
        · exact Or.inl (hc (not_exists.mp single)))
      split
      · exact both.1
      · exact both.2
  have hn := lt_of_le_of_lt (sum_le_sum le) hv
  have sub : P.filter (· ∈ D.filter (x ∉ ·)) = D.filter (x ∉ ·) := by
    ext Y
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hd h.1, h⟩⟩
  unfold L at hn
  rw [sum_sub_distrib, sum_ite_eq', if_pos (hd hm), ← sum_filter, sub, ← mul_sum] at hn
  exact_mod_cast sub_neg.mp hn

private theorem hit_bound (C S H N b : ℤ)
    (hb : 0 ≤ b)
    (h : 0 ≤ 3*C + H ∧ 0 ≤ 4*C + H ∧ 1 ≤ 3*S + N ∧ 1 ≤ 4*S + N)
    (r d : ℤ) (hd : 0 ≤ d) (hr : d ≤ r) :
    r*b ≤ (3*r+d)*(C+S*b) + r*(H+N*b) := by
  have h3 : b ≤ 3*(C+S*b)+(H+N*b) := by nlinarith [h.1, h.2.2.1]
  have h4 : b ≤ 4*(C+S*b)+(H+N*b) := by nlinarith [h.2.1, h.2.2.2]
  linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h4 hd]

private theorem rich_arith (C S H N b : ℤ) (_hb : 0 ≤ b)
    (h : 3*C - H - N = -10 ∧ 3*S - N = 2 ∧ C = 3 ∧ S = 3)
    (r d : ℤ) (hr : 2 ≤ r ∧ d = 2) (size : r ≤ b) :
    0 ≤ (3*r+d)*(C+S*b) + r*(-(H+N*(b+1))) := by
  obtain ⟨hc, hs, hc3, hs3⟩ := h
  subst C S
  have n : N = 7 := by omega
  have h12 : H = 12 := by omega
  subst N H
  obtain ⟨hr, rfl⟩ := hr
  nlinarith [mul_le_mul_of_nonneg_left size (show 0 ≤ r by omega),
      mul_nonneg (show 0 ≤ r-2 by omega) (show 0 ≤ r-2 by omega)]

private theorem outside_arith (C S H N b : ℤ) (hb : 0 ≤ b)
    (hn : 0 ≤ N) (hh : 0 ≤ H)
    (r d : ℤ) (hr : 2 ≤ r ∧ d = 2)
    (hc : 0 ≤ C) (hs : 0 ≤ S) (hl : 0 ≤ 3*S - N)
    (hd : 0 ≤ 3*C - H - N ∨
      ((3*C - H - N = -10 ∧ 3*S - N = 2 ∧ C = 3 ∧ S = 3) ∧ r ≤ b)) :
    0 ≤ (3*r+d)*(C+S*b) + r*(H+N*b) ∧
    0 ≤ (3*r+d)*(C+S*b) + r*(-(H+N*(b+1))) := by
  have rp : 0 ≤ r := by omega
  have dp : 0 ≤ d := by omega
  constructor
  · positivity
  · rcases hd with h|⟨h, size⟩
    · have a : 0 ≤ 3*(C+S*b) - (H+N*(b+1)) := by nlinarith
      linarith only [mul_nonneg rp a, mul_nonneg dp (add_nonneg hc (mul_nonneg hs hb))]
    · exact rich_arith C S H N b hb h r d hr size

set_option maxHeartbeats 900000 in
private theorem full_score
    (P D : Finset (Finset α)) (M : Finset α) (G : Finset α → Finset (Finset (Fin 3)))
    (hd : D ⊆ P) (hm : M ∈ D)
    (regular : ∀ Y ∈ P, univ ∈ G Y ∧ (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y) ∧
      (∅ ∈ G Y ↔ Y ∈ D) ∧ ((∃ i : Fin 3, {i} ∈ G Y) → 2 ≤ Y.card))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0)
    (badOut : ∀ x ∈ M, (∑ Y ∈ P, if x ∈ Y then (∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * (Y.card : ℤ)
        else -((∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * ((Y.card : ℤ) + 1))) < 0)
    (full : ∀ i : Fin 3, {i} ∈ G M)
    (x : α) (hx : x ∈ M)
    (r d : ℤ) (hr : 2 ≤ r ∧ d = 2)
    (E : Finset (Finset α)) (ext : ∀ Y ∈ E, Y ∈ P ∧ Y ∉ D ∧ ∀ i : Fin 3, {i} ∈ G Y)
    (rich_size : ∀ Y ∈ P, Y ∉ D → Y ∉ E → (∀ i : Fin 3, {i} ∈ G Y) → r ≤ Y.card) :
    let K := D.filter fun Y => (G Y).card = 3 ∧ ∃ i : Fin 3, {i} ∈ G Y
    ∃ v : Finset α → ℤ, (∑ Y ∈ P, v Y) < 0 ∧
      v M = r * (12 + 8 * M.card) ∧
      (∀ Y ∈ P, Y ∉ D → Y ∉ E → 0 ≤ v Y) ∧
      (∀ Y ∈ E, r*(2*(Y.card : ℤ)-10) + 6*((Y.card : ℤ)+1) +
        (if x ∈ Y then r*(14*(Y.card : ℤ)+31) else 0) ≤ v Y) ∧
      (∀ Y ∈ D, x ∈ Y → Y ∉ K → r * (Y.card : ℤ) ≤ v Y) ∧
      (∀ Y ∈ K, x ∈ Y → -(d * (Y.card : ℤ)) ≤ v Y) ∧
      (∀ Y ∈ K, x ∉ Y → -((6*r+d) * (Y.card : ℤ)) ≤ v Y) ∧
      (∀ Y ∈ D, x ∉ Y → (Y = ∅ → 0 ≤ v Y) ∧ (d = r → r * (-20 - 9 * Y.card) ≤ v Y)) := by
  intro K
  let v (Y : Finset α) : ℤ :=
    (3*r+d)*(∑ i : Fin 3, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
      else -((X.card : ℤ) + Y.card + 1)) +
    r*(if x ∈ Y then (∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * (Y.card : ℤ)
        else -((∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * ((Y.card : ℤ) + 1)))
  have rp : 0 < r := by omega
  have dp : 0 ≤ d := by omega
  have hv : ∑ Y ∈ P, v Y < 0 := by
    unfold v
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    exact add_neg (mul_neg_of_pos_of_neg (by omega)
      (sum_neg (fun i _ => bad i) univ_nonempty)) (mul_neg_of_pos_of_neg rp (badOut x hx))
  let C (Y) : ℤ := ∑ X ∈ G Y, ∑ i : Fin 3,
    if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1)
  let S (Y) : ℤ := ∑ X ∈ G Y, ∑ i : Fin 3, if i ∈ X then (1 : ℤ) else -1
  let N (Y) : ℤ := (G Y).card
  let H (Y) : ℤ := ∑ X ∈ G Y, (X.card : ℤ)
  have form (Y) : v Y = (3*r+d)*(C Y + S Y * Y.card) +
      r*(if x ∈ Y then H Y + N Y * Y.card else -(H Y + N Y * (Y.card + 1))) := by
    unfold v
    rw [trace_affine]
  have info (Y) (hy : Y ∈ P) := tables (G Y) (regular Y hy).1 (regular Y hy).2.1
  have dataD (Y) (hy : Y ∈ D) := (info Y (hd hy)).2 ((regular Y (hd hy)).2.2.1.mpr hy)
  have thin (Y) (hy : Y ∈ K) : C Y = 3 ∧ S Y = -1 ∧ N Y = 3 ∧ H Y = 4 :=
    (dataD Y (mem_filter.mp hy).1).2.1 (mem_filter.mp hy).2
  refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c,s,n,h⟩ : C M = 0 ∧ S M = 0 ∧ N M = 8 ∧ H M = 12 := (dataD M hm).1 full
    rw [form, if_pos hx, c, s, n, h]
    ring
  · intro Y hy out notE
    obtain ⟨c,s,l,q,t⟩ := (info Y hy).1 (mt (regular Y hy).2.2.1.mp out)
    have b := outside_arith (C Y) (S Y) (H Y) (N Y) Y.card (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (sum_nonneg fun _ _ => Int.natCast_nonneg _) r d hr c s l
      (by by_cases rich : ∀ i : Fin 3, {i} ∈ G Y
          · exact Or.inr ⟨q rich, rich_size Y hy out notE rich⟩
          · exact Or.inl (t rich))
    rw [form]
    split
    · exact b.1
    · exact b.2
  · intro Y hy
    obtain ⟨p,o,q⟩ := ext Y hy
    have hh : 3*C Y - H Y - N Y = -10 ∧ 3*S Y - N Y = 2 ∧ C Y = 3 ∧ S Y = 3 :=
      ((info Y p).1 (mt (regular Y p).2.2.1.mp o)).2.2.2.1 q
    obtain ⟨h1,h2,c,s⟩ := hh
    have n : N Y = 7 := by omega
    have h : H Y = 12 := by omega
    rw [form, n, h, c, s, hr.2]
    split <;> apply le_of_eq <;> ring
  · intro Y hy hit hnt
    rw [form, if_pos hit]
    exact hit_bound (C Y) (S Y) (H Y) (N Y) _ (Int.natCast_nonneg _)
      ((dataD Y hy).2.2.1 fun h => hnt (mem_filter.mpr ⟨hy, h⟩)) r d dp (by omega)
  · intro Y hy hit
    obtain ⟨c,s,n,h⟩ := thin Y hy
    rw [form, if_pos hit, c, s, n, h]
    linarith only [rp,dp]
  · intro Y hy miss
    obtain ⟨c,s,n,h⟩ := thin Y hy
    rw [form, if_neg miss, c, s, n, h]
    linarith only [rp,dp]
  · intro Y hy miss
    rw [form, if_neg miss]
    constructor
    · intro he
      subst Y
      have none : ∀ i : Fin 3, {i} ∉ G ∅ := by
        intro i hi
        have h := (regular _ (hd hy)).2.2.2 ⟨i, hi⟩
        simp at h
      have eq : 6 ≤ C ∅ ∧ N ∅ ≤ 5 ∧ H ∅ ≤ 9 := by
        have mini : ∀ g : Finset (Finset (Fin 3)), univ ∈ g → ∅ ∈ g →
            (∀ i : Fin 3, {i} ∉ g) →
            6 ≤ (∑ X ∈ g, ∑ i : Fin 3, if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1)) ∧
            g.card ≤ 5 ∧ (∑ X ∈ g, (X.card : ℤ)) ≤ 9 := by decide +kernel
        obtain ⟨c,n,h⟩ := mini _ (regular _ (hd hy)).1 ((regular _ (hd hy)).2.2.1.mpr hy) none
        exact ⟨c, by unfold N; exact_mod_cast n, h⟩
      obtain ⟨c,n,h⟩ := eq
      rw [card_empty, Nat.cast_zero]
      linarith only [rp, dp, mul_le_mul_of_nonneg_left c (show 0 ≤ 3*r+d by omega),
        mul_le_mul_of_nonneg_left n rp.le, mul_le_mul_of_nonneg_left h rp.le]
    · intro dr
      have z : -20 ≤ 4*C Y - H Y - N Y ∧ -9 ≤ 4*S Y - N Y := (dataD Y hy).2.2.2
      have f : -20 - 9 * (Y.card : ℤ) ≤ 4*(C Y + S Y * Y.card) + -(H Y + N Y * (Y.card + 1)) := by
        linarith only [z.1, mul_le_mul_of_nonneg_right z.2 (Int.natCast_nonneg Y.card)]
      rw [dr]
      linarith only [mul_le_mul_of_nonneg_left f rp.le]

/-- At most one nonempty member can miss a point when distinct
proper nonempty members join to the maximum. -/
private theorem low_omissions (D : Finset (Finset α)) (M : Finset α)
    (sub : ∀ Y ∈ D, Y ⊆ M)
    (join : ∀ Y ∈ D, Y.Nonempty → ∀ Z ∈ D, Z.Nonempty → Y ≠ Z → Y ∪ Z = M)
    (x : α) (hx : x ∈ M) :
    ∑ Y ∈ D.filter (x ∉ ·), Y.card ≤ M.card := by
  by_cases h : ∃ A ∈ D, A.Nonempty ∧ x ∉ A
  · obtain ⟨A,hA,ha,miss⟩ := h
    apply le_trans _ (card_le_card (sub A hA))
    rw [← sum_erase_add _ _ (mem_filter.mpr ⟨hA, miss⟩ : A ∈ D.filter (x ∉ ·))]
    suffices (∑ Y ∈ (D.filter (x ∉ ·)).erase A, Y.card) = 0 by omega
    apply sum_eq_zero
    intro Y hY
    obtain ⟨ne,h⟩ := mem_erase.mp hY
    obtain ⟨hy,absent⟩ := mem_filter.mp h
    by_contra nonzero
    have t := join Y hy (card_pos.mp (Nat.pos_of_ne_zero nonzero)) A hA ha ne
    rw [← t, mem_union] at hx
    exact hx.elim absent miss
  · apply le_trans _ (Nat.zero_le M.card)
    apply le_of_eq
    exact sum_eq_zero fun Y hy => card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      (fun p => h ⟨Y,(mem_filter.mp hy).1,p,(mem_filter.mp hy).2⟩))

set_option maxHeartbeats 600000 in
/-- If there is a thin part A, choose a point outside A. All the other
nonempty outside members contain that point. The top covers A and
a uniform allowance for each of the other thin parts. -/
private theorem thin_budget (P D K : Finset (Finset α)) (M A : Finset α)
    (hd : D ⊆ P) (hk : K ⊆ D) (hm : M ∈ D) (nm : M ∉ K) (ha : A ∈ K)
    (sub : ∀ Y ∈ D, Y ⊆ M)
    (r d : ℤ) (rp : 0 < r) (dp : 0 ≤ d) (allow : d * K.card ≤ 2*r)
    (x : α) (missA : x ∉ A) (hit : ∀ Y ∈ D, Y.Nonempty → Y ≠ A → x ∈ Y)
    (v : Finset α → ℤ) (top : v M = r * (12 + 8 * M.card))
    (outside : ∀ Y ∈ P, Y ∉ D → 0 ≤ v Y)
    (big : ∀ Y ∈ D, x ∈ Y → Y ∉ K → r * (Y.card : ℤ) ≤ v Y)
    (thin : ∀ Y ∈ K, x ∈ Y → -(d * (Y.card : ℤ)) ≤ v Y)
    (lostA : ∀ Y ∈ K, x ∉ Y → -((6*r+d) * (Y.card : ℤ)) ≤ v Y)
    (empty : ∀ Y ∈ D, x ∉ Y → Y = ∅ → 0 ≤ v Y) :
    0 ≤ ∑ Y ∈ P, v Y := by
  let L (Y : Finset α) : ℤ :=
    (if Y = M then r*(12+8*(M.card : ℤ)) else 0) -
    (if Y = A then 6*r*(M.card : ℤ) else 0) -
    (if Y ∈ K then d*(M.card : ℤ) else 0)
  have ne : M ≠ A := fun h => nm (h.symm ▸ ha)
  have bound (Y) (hy : Y ∈ P) : L Y ≤ v Y := by
    unfold L
    by_cases em : Y = M
    · subst Y
      simp [ne, nm, top]
    by_cases ea : Y = A
    · subst Y
      rw [if_neg em, if_pos rfl, if_pos ha]
      have c : (A.card : ℤ) ≤ M.card := by exact_mod_cast card_le_card (sub A (hk ha))
      linarith only [lostA A ha missA, mul_le_mul_of_nonneg_left c (show 0 ≤ 6*r+d by omega)]
    rw [if_neg em, if_neg ea, sub_zero]
    by_cases hyD : Y ∈ D
    · by_cases xy : x ∈ Y
      · by_cases hyK : Y ∈ K
        · rw [if_pos hyK]
          have c : (Y.card : ℤ) ≤ M.card := by exact_mod_cast card_le_card (sub Y hyD)
          linarith only [thin Y hyK xy, mul_le_mul_of_nonneg_left c dp]
        · rw [if_neg hyK, sub_zero]
          exact le_trans (mul_nonneg rp.le (Int.natCast_nonneg _)) (big Y hyD xy hyK)
      · have emp := not_nonempty_iff_eq_empty.mp (fun hn => xy (hit Y hyD hn ea))
        apply le_trans _ (empty Y hyD xy emp)
        exact sub_nonpos.mpr (by split <;> positivity)
    · rw [if_neg (mt (@hk Y) hyD), sub_zero]
      exact outside Y hy hyD
  apply le_trans _ (sum_le_sum bound)
  have eq : P.filter (· ∈ K) = K := by
    ext Y
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hd (hk h), h⟩⟩
  unfold L
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (hd hm),
    if_pos (hd (hk ha)), ← sum_filter, eq, sum_const, nsmul_eq_mul]
  linarith only [rp, mul_le_mul_of_nonneg_right allow (Int.natCast_nonneg M.card)]

/-- Without thin parts, the point is taken in a largest proper member B.
Even the largest possible loss elsewhere is covered by B and the maximum. -/
private theorem thick_budget (P D : Finset (Finset α)) (M B : Finset α)
    (hd : D ⊆ P) (hm : M ∈ D) (hb : B ∈ D) (bm : B ≠ M)
    (sub : ∀ Y ∈ D, Y ⊆ M)
    (large : ∀ Y ∈ D, Y ≠ M → Y.card ≤ B.card)
    (join : ∀ Y ∈ D, Y.Nonempty → ∀ Z ∈ D, Z.Nonempty → Y ≠ Z → Y ∪ Z = M)
    (x : α) (hx : x ∈ B) (v : Finset α → ℤ)
    (top : v M = 2 * (12 + 8 * M.card))
    (outside : ∀ Y ∈ P, Y ∉ D → 0 ≤ v Y)
    (big : ∀ Y ∈ D, x ∈ Y → 2 * (Y.card : ℤ) ≤ v Y)
    (loss : ∀ Y ∈ D, x ∉ Y → (Y = ∅ → 0 ≤ v Y) ∧ 2 * (-20 - 9 * Y.card) ≤ v Y) :
    0 ≤ ∑ Y ∈ P, v Y := by
  have pay := big B hb hx
  have hm' := hd hm
  have hb' : B ∈ P.erase M := mem_erase.mpr ⟨bm,hd hb⟩
  rw [← sum_erase_add _ _ hm', ← sum_erase_add _ _ hb']
  let Q := (P.erase M).erase B
  have why (Y) (hy : Y ∈ Q) (neg : v Y < 0) : Y ∈ D ∧ Y.Nonempty ∧ x ∉ Y ∧ Y ≠ M := by
    obtain ⟨ne,h⟩ := mem_erase.mp (mem_erase.mp hy).2
    have d : Y ∈ D := by by_contra h'; exact neg.not_ge (outside Y h h')
    have miss : x ∉ Y := fun h' => neg.not_ge ((show (0:ℤ) ≤ 2 * Y.card by positivity).trans (big Y d h'))
    exact ⟨d,nonempty_iff_ne_empty.mpr (fun he => neg.not_ge ((loss Y d miss).1 he)),miss,ne⟩
  by_cases hn : ∃ Y ∈ Q, v Y < 0
  · obtain ⟨A,hA,va⟩ := hn
    obtain ⟨ad,an,ax,ne⟩ := why A hA va
    have ac := large A ad ne
    have am := card_lt_card (show A ⊂ M from ⟨sub A ad, fun h => ne (Subset.antisymm (sub A ad) h)⟩)
    have loan := (loss A ad ax).2
    have nonneg : 0 ≤ ∑ Y ∈ Q.erase A, v Y := by
      apply sum_nonneg
      intro Y hY
      obtain ⟨ya,hy⟩ := mem_erase.mp hY
      by_contra! vy
      obtain ⟨yd,yn,yx,_⟩ := why Y hy vy
      have h : x ∈ Y ∪ A := (join Y yd yn A ad an ya).symm ▸ sub B hb hx
      exact (mem_union.mp h).elim yx ax
    have eq := sum_erase_add Q v hA
    unfold Q at eq nonneg
    omega
  · have nonneg : 0 ≤ ∑ Y ∈ Q, v Y := sum_nonneg fun Y hy => le_of_not_gt (fun h => hn ⟨Y, hy, h⟩)
    unfold Q at nonneg
    omega

private theorem thin_count (K : Finset (Finset α)) (M X : Finset α)
    (hX : X ⊆ M) (notSub : ∀ Y ∈ K, ¬ X ⊆ Y)
    (join : ∀ Y ∈ K, ∀ Z ∈ K, Y ≠ Z → Y ∪ Z = M) :
    K.card ≤ X.card := by
  classical
  have h (Y) (hy : Y ∈ K) : ∃ x ∈ X, x ∉ Y := by
    by_contra! h
    exact notSub Y hy (fun _ hx => h _ hx)
  by_cases hn : K.Nonempty
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨x,_⟩ := h A ha
    let _ : Nonempty α := ⟨x⟩
    choose! f hf hg using h
    apply card_le_card_of_injOn f (fun Y hY => hf Y hY)
    intro Y hY Z hZ eq
    by_contra ne
    have hmem : f Y ∈ Y ∪ Z := (join Y hY Z hZ ne).symm ▸ hX (hf Y hY)
    exact (mem_union.mp hmem).elim (hg Y hY) (by rw [eq]; exact hg Z hZ)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

/-- Counting unions in a family on M, used below on the traces in M
of the outside parts which have all three singletons. -/
private theorem lift_disjoint (T : Finset (Finset α))
    (closed : ∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T)
    (S : Finset (Finset α)) (W : Finset α) (hw : W ∈ T)
    (U : Finset α) (huw : U ⊆ W) (l : ℕ)
    (good : ∀ A ∈ S, A ∈ T ∧ Disjoint A U ∧ W ⊆ A ∪ U ∧ A.card + U.card = l) :
    S.card ≤ (T.filter fun A => A.card = l).card := by
  have eq (A) (h : A ∈ S) : A ∪ W = A ∪ U :=
    Subset.antisymm (union_subset subset_union_left (good A h).2.2.1)
      (union_subset subset_union_left (Subset.trans huw subset_union_right))
  apply card_le_card_of_injOn (fun A => A ∪ U)
  · intro A ha
    change A ∪ U ∈ T.filter fun A => A.card = l
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [← eq A ha]
      exact closed A (good A ha).1 W hw
    · rw [card_union_of_disjoint (good A ha).2.1]
      exact (good A ha).2.2.2
  · have undo (A) (h : A ∈ S) : (A ∪ U) \ U = A := by
      simp [union_sdiff_distrib, sdiff_eq_self_of_disjoint (good A h).2.1]
    intro A ha B hb h
    exact (undo A ha).symm.trans ((congrArg (· \ U) h).trans (undo B hb))

private theorem cover_count (S : Finset (Finset α)) (U : Finset α) (m : ℕ)
    (meet : ∀ A ∈ S, ∃ x ∈ U, x ∈ A)
    (cap : ∀ x ∈ U, (S.filter (x ∈ ·)).card ≤ m) : S.card ≤ U.card * m := by
  let g (x : α) := S.filter (x ∈ ·)
  have sub : S ⊆ U.biUnion g := by
    intro A ha
    obtain ⟨x,hx,h⟩ := meet A ha
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,h⟩⟩
  calc
    _ ≤ (U.biUnion g).card := card_le_card sub
    _ ≤ ∑ x ∈ U, (g x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ U, m := sum_le_sum cap
    _ = _ := by simp

private theorem one_free (S : Finset (Finset α)) (W M : Finset α)
    (good : ∀ A ∈ S, A ⊆ M ∧ W ⊆ A ∧ A.card = W.card + 1) :
    S.card ≤ M.card := by
  by_cases e : S.Nonempty
  · obtain ⟨A,hA⟩ := e
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < A.card by rw [(good A hA).2.2]; omega)
    let _ : Nonempty α := ⟨x⟩
    have g (B) (h : B ∈ S) : ∃ x, B \ W = {x} := by
      apply card_eq_one.mp
      rw [card_sdiff_of_subset (good B h).2.1, (good B h).2.2]
      omega
    choose! f hf using g
    apply card_le_card_of_injOn f
    · intro B h
      exact (good B h).1 (sdiff_subset (show f B ∈ B \ W by rw [hf B h]; simp))
    · intro B hb C hc eq
      have t : B \ W = C \ W := by rw [hf B hb,hf C hc,eq]
      calc B = B \ W ∪ W := (sdiff_union_of_subset (good B hb).2.1).symm
           _ = C := by rw [t, sdiff_union_of_subset (good C hc).2.1]
  · rw [not_nonempty_iff_eq_empty.mp e, card_empty]
    exact Nat.zero_le _

private theorem meet_three (S : Finset (Finset α)) (i : α) (B M : Finset α)
    (avoid : i ∉ B)
    (good : ∀ A ∈ S, A ⊆ M ∧ A.card = 3 ∧ i ∈ A ∧ ¬Disjoint A B) :
    S.card ≤ B.card * M.card := by
  apply cover_count S B M.card
  · intro A ha
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (good A ha).2.2.2
    exact ⟨x,hy,hx⟩
  · intro x hx
    apply one_free _ {i,x} M
    intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    obtain ⟨sub,c,hi,_⟩ := good A a
    have ne : i ≠ x := by rintro rfl; contradiction
    exact ⟨sub,insert_subset hi (singleton_subset_iff.mpr b),by simp [ne,c]⟩

private theorem pairs_count (T : Finset (Finset α)) (M : Finset α)
    (sub : ∀ A ∈ T, A ⊆ M)
    (closed : ∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T) :
    (T.filter fun A => A.card = 2).card ≤
      6 * M.card + (T.filter fun A => A.card = 8).card := by
  classical
  let P := T.filter fun A => A.card = 2
  by_cases h : P.Nonempty
  · let small := T.filter (fun A => A.card ≤ 6 ∧ A.card % 2 = 0)
    have he : small.Nonempty := by
      obtain ⟨A,hA⟩ := h
      obtain ⟨a,b⟩ := mem_filter.mp hA
      exact ⟨A,mem_filter.mpr ⟨a,by omega⟩⟩
    obtain ⟨W,hW,maxW⟩ := small.exists_max_image card he
    obtain ⟨hw,w6,even⟩ := mem_filter.mp hW
    have l : (P.filter (fun A => ¬Disjoint A W)).card ≤ 6 * M.card := by
      apply le_trans _ (Nat.mul_le_mul_right M.card w6)
      apply cover_count _ W _
      · intro A hA
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hA).2
        exact ⟨x,hy,hx⟩
      · intro x _
        apply one_free _ {x} M
        intro A hA
        obtain ⟨ha,hx⟩ := mem_filter.mp hA
        obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp ha).1
        exact ⟨sub A a, singleton_subset_iff.mpr hx,by simp [b]⟩
    have r : (P.filter (fun A => Disjoint A W)).card ≤ (T.filter fun A => A.card = 8).card := by
      apply lift_disjoint T closed _ W hw W (Subset.refl _)
      intro A hA
      obtain ⟨ha,hx⟩ := mem_filter.mp hA
      obtain ⟨a,b⟩ := mem_filter.mp ha
      refine ⟨a,hx,subset_union_right,?_⟩
      have eq := card_union_of_disjoint hx
      by_contra g
      have s : A ∪ W ∈ small := mem_filter.mpr ⟨closed A a W hw,by omega⟩
      have := maxW _ s
      omega
    have e := card_filter_add_card_filter_not (s := P) (fun A => Disjoint A W)
    change P.card ≤ _
    omega
  · change P.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

private theorem triples_count (T : Finset (Finset α)) (M : Finset α)
    (sub : ∀ A ∈ T, A ⊆ M)
    (closed : ∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T) :
    (T.filter fun A => A.card = 3).card ≤ 9 * M.card +
      (T.filter fun A => A.card = 5).card + 2 * (T.filter fun A => A.card = 6).card := by
  classical
  let R := T.filter fun A => A.card = 3
  let avoid (A : Finset α) := R.filter (fun X => Disjoint X A)
  let meet (A : Finset α) := R.filter (fun X => ¬Disjoint X A)
  have part (A) : (avoid A).card + (meet A).card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun X => Disjoint X A)
  have six (A) (ha : A ∈ R) : (avoid A).card ≤ (T.filter fun X => X.card = 6).card := by
    obtain ⟨ta,ca⟩ := mem_filter.mp ha
    apply lift_disjoint T closed _ A ta A (Subset.refl _)
    intro X hX
    obtain ⟨hx,h⟩ := mem_filter.mp hX
    exact ⟨(mem_filter.mp hx).1,h,subset_union_right,by rw [(mem_filter.mp hx).2,ca]⟩
  change R.card ≤ _
  by_cases h : R.Nonempty
  · obtain ⟨A,ha⟩ := h
    have ca := (mem_filter.mp ha).2
    by_cases sep : ∃ B ∈ R, ∃ C ∈ R, Disjoint B C
    · obtain ⟨B,hB,C,hC,d⟩ := sep
      let both := (meet B).filter fun X => ¬Disjoint X C
      have small : both.card ≤ 9 * M.card := by
        have e : 9 * M.card = B.card * (C.card * M.card) := by
          rw [(mem_filter.mp hB).2,(mem_filter.mp hC).2]; ring
        rw [e]
        apply cover_count _ B _
        · intro X hX
          obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp hX).1).2
          exact ⟨x,hy,hx⟩
        · intro i hi
          apply meet_three _ i C M (disjoint_left.mp d hi)
          intro X hX
          obtain ⟨h,ix⟩ := mem_filter.mp hX
          obtain ⟨h',c⟩ := mem_filter.mp h
          obtain ⟨tx,cx⟩ := mem_filter.mp (mem_filter.mp h').1
          exact ⟨sub X tx,cx,ix,c⟩
      have le : ((meet B).filter (fun X => Disjoint X C)).card ≤ (avoid C).card :=
        card_le_card (fun X hx => mem_filter.mpr
          ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
      have p : ((meet B).filter (fun X => Disjoint X C)).card + both.card = (meet B).card :=
        card_filter_add_card_filter_not (s := meet B) (fun X => Disjoint X C)
      have sb := six B hB
      have sc := six C hC
      have eq := part B
      omega
    by_cases shared : ∃ i ∈ A, ∀ B ∈ R, i ∈ B
    · obtain ⟨i,hi,all⟩ := shared
      let U := A.erase i
      have u : U.card = 2 := by simp [U,card_erase_of_mem hi,ca]
      have f : (avoid U).card ≤ (T.filter fun X => X.card = 5).card := by
        apply lift_disjoint T closed _ A (mem_filter.mp ha).1 U (erase_subset _ _)
        intro X hX
        obtain ⟨r,d⟩ := mem_filter.mp hX
        refine ⟨(mem_filter.mp r).1,d,?_,by rw [(mem_filter.mp r).2,u]⟩
        intro y hy
        by_cases z : y = i
        · exact mem_union.mpr (Or.inl (z.symm ▸ all X r))
        · exact mem_union.mpr (Or.inr (mem_erase.mpr ⟨z,hy⟩))
      have g : (meet U).card ≤ U.card * M.card := by
        apply meet_three _ i U M (notMem_erase _ _)
        intro X hX
        obtain ⟨r,d⟩ := mem_filter.mp hX
        exact ⟨sub _ (mem_filter.mp r).1,(mem_filter.mp r).2,all X r,d⟩
      rw [u] at g
      have eq := part U
      omega
    · push Not at shared
      have g : R.card ≤ A.card * (3 * M.card) := by
        apply cover_count R A _
        · intro X hX
          obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp (show ¬Disjoint A X from fun d => sep ⟨A,ha,X,hX,d⟩)
          exact ⟨i,hi,hj⟩
        · intro i hi
          obtain ⟨B,hB,hx⟩ := shared i hi
          have b := (mem_filter.mp hB).2
          rw [← b]
          apply meet_three _ i B M hx
          intro X hX
          obtain ⟨r,hit⟩ := mem_filter.mp hX
          exact ⟨sub _ (mem_filter.mp r).1,(mem_filter.mp r).2,hit, fun d => sep ⟨X,r,B,hB,d⟩⟩
      rw [ca] at g
      omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

private theorem small_counts (T : Finset (Finset α)) (M : Finset α) (sub : ∀ A ∈ T, A ⊆ M) :
    (T.filter fun A => A.card = 0).card ≤ 1 ∧
    (T.filter fun A => A.card = 1).card ≤ M.card := by
  constructor
  · have h : T.filter (fun A => A.card = 0) ⊆ {∅} := fun A ha =>
      mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp ha).2)
    simpa only [card_singleton] using card_le_card h
  · exact one_free _ ∅ M (fun A ha =>
      ⟨sub A (mem_filter.mp ha).1,empty_subset _,by simpa using (mem_filter.mp ha).2⟩)

set_option maxHeartbeats 500000 in
private theorem deficit (T : Finset (Finset α)) (M : Finset α)
    (sub : ∀ A ∈ T, A ⊆ M) (closed : ∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T) :
    -(48 * (M.card : ℤ) + 8) ≤ ∑ A ∈ T, (2 * (A.card : ℤ) - 8) ∧
    ((∀ A ∈ T, 3 ≤ A.card) → -(18 * (M.card : ℤ)) ≤ ∑ A ∈ T, (2 * (A.card : ℤ) - 8)) := by
  let ind (k : ℕ) (A : Finset α) : ℤ := if A.card = k then 1 else 0
  let count (k : ℕ) := (T.filter fun A => A.card = k).card
  have counts (k) : (∑ A ∈ T, ind k A) = (count k : ℤ) := by
    simp only [ind, ← sum_filter]
    simp [count]
  let cost (A : Finset α) := 2 * ind 5 A + 4 * ind 6 A + 4 * ind 8 A -
      8 * ind 0 A - 6 * ind 1 A - 4 * ind 2 A - 2 * ind 3 A
  have point (A : Finset α) : cost A ≤ 2 * (A.card : ℤ) - 8 := by
    unfold cost ind
    split_ifs <;> omega
  have h := sum_le_sum (s := T) (fun A _ => point A)
  simp only [cost, sum_sub_distrib, sum_add_distrib, ← mul_sum, counts] at h
  have p : count 2 ≤ 6*M.card + count 8 := pairs_count T M sub closed
  have t : count 3 ≤ 9*M.card + count 5 + 2 * count 6 := triples_count T M sub closed
  obtain ⟨z,o⟩ : count 0 ≤ 1 ∧ count 1 ≤ M.card := small_counts T M sub
  simp only [sum_sub_distrib, ← mul_sum]
  constructor
  · omega
  · intro all
    have e (k) (hk : k < 3) : count k = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun A hA => by
        obtain ⟨ha,rfl⟩ := mem_filter.mp hA
        exact hk.not_ge (all A ha)
    have := e 0 (by decide)
    have := e 1 (by decide)
    have := e 2 (by decide)
    omega

private theorem tiny_deficit (T : Finset (Finset α)) (M : Finset α)
    (sub : ∀ A ∈ T, A ⊆ M) (f : Finset α → ℤ)
    (lb : ∀ A ∈ T, -8 ≤ f A) (big : ∀ A ∈ T, 2 ≤ A.card → 0 ≤ f A) :
    -(8 * (M.card : ℤ) + 8) ≤ ∑ A ∈ T, f A := by
  let g (A : Finset α) := (if A.card = 0 then (-8 : ℤ) else 0) +
    (if A.card = 1 then (-8 : ℤ) else 0)
  have h : ∑ A ∈ T, g A ≤ ∑ A ∈ T, f A := by
    apply sum_le_sum
    intro A ha
    have := lb A ha
    have := big A ha
    unfold g
    split_ifs <;> omega
  simp only [g, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h
  obtain ⟨z,o⟩ := small_counts T M sub
  omega

/-- For an escaping rich part, every member of K can be added.
Those unions which are proper in M and contain x are distinct. -/
private theorem bonus (T K : Finset (Finset α)) (M B : Finset α)
    (sub : ∀ A ∈ T, A ⊆ M) (hm : M ∈ T) (hb : B ∈ T)
    (pushB : ∀ Y ∈ K, B ∪ Y ∈ T)
    (proper : ∀ Y ∈ K, Y ⊂ M)
    (join : ∀ Y ∈ K, ∀ Z ∈ K, Y ≠ Z → Y ∪ Z = M)
    (x : α) (hx : x ∈ M) (n : ℕ) (h : n + B.card + 1 ≤ K.card) :
    n * M.card ≤ ∑ A ∈ T.filter (x ∈ ·), A.card := by
  classical
  let L := K.filter fun Y => ¬ B ∪ Y = M
  have few : (K.filter (fun Y => B ∪ Y = M)).card ≤ B.card := by
    apply thin_count _ M B (sub B hb)
    · intro Y hy le
      obtain ⟨a,e⟩ := mem_filter.mp hy
      rw [union_eq_right.mpr le] at e
      exact (proper Y a).ne e
    · exact fun Y hy Z hz => join Y (mem_filter.mp hy).1 Z (mem_filter.mp hz).1
  have plenty : n + 1 ≤ L.card := by
    have eq := card_filter_add_card_filter_not (s := K) (fun Y => B ∪ Y = M)
    unfold L
    omega
  let U := L.image (fun Y => B ∪ Y)
  have openL (Y) (hy : Y ∈ L) : B ∪ Y ≠ M := (mem_filter.mp hy).2
  have joinU : ∀ C ∈ U, ∀ D ∈ U, C ≠ D → C ∪ D = M := by
    intro C hc D hd ne
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hc
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hd
    have j := join Y (mem_filter.mp hy).1 Z (mem_filter.mp hz).1 (by rintro rfl; contradiction)
    rw [show (B ∪ Y) ∪ (B ∪ Z) = B ∪ (Y ∪ Z) by ext; simp; tauto,j,union_eq_right.mpr (sub B hb)]
  have inj : Set.InjOn (fun Y => B ∪ Y) ↑L := by
    intro Y hy Z hz e
    by_contra ne
    have j := join Y (mem_filter.mp hy).1 Z (mem_filter.mp hz).1 ne
    have t : (B ∪ Y) ∪ (B ∪ Z) = M := by rw [show (B ∪ Y) ∪ (B ∪ Z) = B ∪ (Y ∪ Z) by ext; simp; tauto,j,union_eq_right.mpr (sub B hb)]
    change B ∪ Y = B ∪ Z at e
    exact openL Y hy (by rw [← e,union_idempotent] at t; exact t)
  let V := U.filter (x ∈ ·)
  have nv : n ≤ V.card := by
    have b : (U.filter (x ∉ ·)).card ≤ 1 := by
      apply card_le_one.mpr
      intro C hc D hd
      by_contra ne
      have z := joinU C (mem_filter.mp hc).1 D (mem_filter.mp hd).1 ne
      rw [← z,mem_union] at hx
      exact hx.elim (mem_filter.mp hc).2 (mem_filter.mp hd).2
    have p : U.card = L.card := card_image_of_injOn inj
    have q := card_filter_add_card_filter_not (s := U) (x ∈ ·)
    unfold V
    omega
  have vT : V ⊆ (T.filter (x ∈ ·)).erase M := by
    intro A ha
    obtain ⟨hu, h⟩ := mem_filter.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨openL Y hy,mem_filter.mpr ⟨pushB Y (mem_filter.mp hy).1,h⟩⟩
  have dis : Set.PairwiseDisjoint (↑V : Set (Finset α)) (fun Y => M \ Y) := by
    intro C hc D hd ne
    apply disjoint_left.mpr
    intro y h1 h2
    have yM := (mem_sdiff.mp h1).1
    rw [← joinU _ (mem_filter.mp hc).1 _ (mem_filter.mp hd).1 ne,mem_union] at yM
    exact yM.elim (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2
  have holes : ∑ Y ∈ V, (M \ Y).card ≤ M.card := by
    rw [← card_biUnion dis]
    exact card_le_card (biUnion_subset.mpr (fun _ _ => sdiff_subset))
  have eq : (∑ Y ∈ V, (M \ Y).card) + ∑ Y ∈ V, Y.card = V.card * M.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _Y ∈ V, M.card := by
        refine sum_congr rfl (fun Y hY => ?_)
        have hy := sub Y (mem_filter.mp (mem_erase.mp (vT hY)).2).1
        rw [card_sdiff_of_subset hy,Nat.sub_add_cancel (card_le_card hy)]
      _ = _ := by simp
  rw [← sum_erase_add _ _ (mem_filter.mpr ⟨hm,hx⟩ : M ∈ T.filter (x ∈ ·))]
  have le := sum_le_sum_of_subset_of_nonneg (f := card) vT (fun _ _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_right M.card nv
  omega

set_option maxHeartbeats 600000 in
private theorem escape_slice (T K : Finset (Finset α)) (M : Finset α)
    (sub : ∀ A ∈ T, A ⊆ M) (hm : M ∈ T)
    (closed : ∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T)
    (pushK : ∀ B ∈ T, ∀ Y ∈ K, B ∪ Y ∈ T)
    (proper : ∀ Y ∈ K, Y ⊂ M)
    (join : ∀ Y ∈ K, ∀ Z ∈ K, Y ≠ Z → Y ∪ Z = M)
    (x : α) (hx : x ∈ M) (r : ℤ) (hr : r = max 2 (K.card : ℤ))
    (f : Finset α → ℤ)
    (cost : ∀ A ∈ T,
      r*(2*(A.card : ℤ)-8) + 6*((A.card : ℤ)+2) +
        (if x ∈ A then r*(14*(A.card : ℤ)+45) else 0) ≤ f A) :
    0 ≤ ∑ A ∈ T, f A := by
  have rp : 0 < r := by omega
  let g (A : Finset α) : ℤ := r*(2*(A.card : ℤ)-8)+6*((A.card : ℤ)+2)
  let V := T.filter (x ∈ ·)
  let q : ℤ := ∑ A ∈ V, (A.card : ℤ)
  have le : (∑ A ∈ T, g A) + r * (14*q+45*V.card) ≤ ∑ A ∈ T, f A := by
    have h := sum_le_sum cost
    rw [sum_add_distrib, ← sum_filter, ← mul_sum] at h
    simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (V.card : ℤ),
      g, q, V] using h
  have v : (1:ℤ) ≤ V.card := by
    exact_mod_cast (show 1 ≤ V.card from card_pos.mpr ⟨M,mem_filter.mpr ⟨hm,hx⟩⟩)
  have m : (M.card : ℤ) ≤ q := by
    have := single_le_sum (s := V) (f := fun Y => (Y.card : ℤ))
      (fun _ _ => Int.natCast_nonneg _) (mem_filter.mpr ⟨hm,hx⟩ : M ∈ V)
    exact this
  suffices h : -(14*q+45*V.card)*r ≤ ∑ A ∈ T, g A by linarith only [le,h]
  by_cases low : r ≤ 6
  · let c (A : Finset α) : ℤ := if A.card < 2 then -8 else 0
    have bound := tiny_deficit T M sub c (fun A _ => by unfold c; split <;> decide)
      (fun A _ big => by unfold c; rw [if_neg (not_lt.mpr big)])
    apply le_trans _ (sum_le_sum (s := T) (f := fun A => c A * r) (g := g) (by
      intro A _
      unfold c g
      split <;> nlinarith))
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ rp.le
    omega
  have big : 7 ≤ K.card := by omega
  have bump (B) (hb : B ∈ T) (n : ℕ) (sz : n + B.card + 1 ≤ K.card) :
      (n : ℤ) * M.card ≤ q := by
    have b := bonus T K M B sub hm hb (pushK B hb) proper join x hx n sz
    unfold q V
    exact_mod_cast b
  have base := deficit T M sub closed
  apply le_trans _ (sum_le_sum (s := T) (f := fun A => (2*(A.card : ℤ)-8)*r)
    (g := g) (by intro A _; unfold g; linarith only [Int.natCast_nonneg A.card]))
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ rp.le
  by_cases h : ∃ B ∈ T, B.card ≤ 2
  · obtain ⟨B,hb,small⟩ := h
    have := bump B hb 4 (by omega)
    norm_num at this
    omega
  · push Not at h
    by_cases t : ∃ B ∈ T, B.card = 3
    · obtain ⟨B,hb,three⟩ := t
      have := bump B hb 3 (by omega)
      norm_num at this
      have := base.2 h
      omega
    · push Not at t
      apply le_trans _ (sum_nonneg (s := T) (f := fun A => 2*(A.card : ℤ)-8)
        (fun A ha => by have hh := h A ha; have tt := t A ha; omega))
      omega

set_option maxHeartbeats 600000 in
/-- Group escaping rich outside parts by the nonempty part left after
deleting M. Their intersections with M form a union-closed family on M. -/
private theorem escape_all (E K : Finset (Finset α)) (M : Finset α)
    (out : ∀ Y ∈ E, ¬ Y ⊆ M)
    (closed : ∀ A ∈ E, ∀ B ∈ E, A ∪ B ∈ E)
    (pushM : ∀ Y ∈ E, Y ∪ M ∈ E)
    (pushK : ∀ B ∈ E, ∀ Y ∈ K, B ∪ Y ∈ E)
    (proper : ∀ Y ∈ K, Y ⊂ M)
    (join : ∀ Y ∈ K, ∀ Z ∈ K, Y ≠ Z → Y ∪ Z = M)
    (x : α) (hx : x ∈ M) (r : ℤ) (hr : r = max 2 (K.card : ℤ))
    (v : Finset α → ℤ)
    (cost : ∀ Y ∈ E,
      r*(2*(Y.card : ℤ)-10) + 6*((Y.card : ℤ)+1) +
        (if x ∈ Y then r*(14*(Y.card : ℤ)+31) else 0) ≤ v Y) :
    0 ≤ ∑ Y ∈ E, v Y := by
  classical
  have rp : 0 < r := by omega
  rw [← sum_fiberwise_of_maps_to (g := fun Y => Y \ M) (t := E.image (· \ M))
    (fun Y hy => mem_image_of_mem _ hy)]
  apply sum_nonneg
  intro Z hz
  let S := E.filter fun Y => Y \ M = Z
  let T := S.image fun Y => Y ∩ M
  obtain ⟨Y₀,h₀,e₀⟩ := mem_image.mp hz
  have eq (Y) (hy : Y ∈ S) : Z ∪ (Y ∩ M) = Y := by
    rw [← (mem_filter.mp hy).2,sdiff_union_inter]
  have inj : Set.InjOn (fun Y => Y ∩ M) ↑S := by
    intro Y hy B hb same
    exact (eq Y hy).symm.trans ((congrArg (Z ∪ ·) same).trans (eq B hb))
  have top : M ∈ T := by
    refine mem_image.mpr ⟨Y₀ ∪ M,mem_filter.mpr ⟨pushM Y₀ h₀, ?_⟩, ?_⟩
    · simp [union_sdiff_distrib,e₀]
    · ext; simp
  have joinS (Y) (hy : Y ∈ S) (B) (hb : B ∈ S) : Y ∪ B ∈ S := by
    obtain ⟨y,a⟩ := mem_filter.mp hy
    obtain ⟨b,c⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨closed Y y B b, by rw [union_sdiff_distrib,a,c,union_idempotent]⟩
  let f (A : Finset α) := v (Z ∪ A)
  have sum : ∑ A ∈ T, f A = ∑ Y ∈ S, v Y := by
    unfold T
    rw [sum_image inj]
    exact sum_congr rfl fun Y hy => congrArg v (eq Y hy)
  change 0 ≤ ∑ Y ∈ S, v Y
  rw [← sum]
  refine escape_slice T K M ?_ top ?_ ?_ proper join x hx r hr f ?_
  · intro A ha
    obtain ⟨Y,_,rfl⟩ := mem_image.mp ha
    exact inter_subset_right
  · intro A ha B hb
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨X,hh,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨Y ∪ X,joinS Y hy X hh,by ext; simp; tauto⟩
  · intro A ha B hb
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨y,a⟩ := mem_filter.mp hy
    have b := (proper B hb).1
    refine mem_image.mpr ⟨Y ∪ B,mem_filter.mpr ⟨pushK Y y B hb,?_⟩,?_⟩
    · rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr b]
      simpa using a
    · ext i
      have bi : i ∈ B → i ∈ M := fun h => b h
      simp only [mem_inter,mem_union]
      tauto
  · intro A ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    unfold f
    rw [eq Y hy]
    have y := (mem_filter.mp hy).1
    have lt : (Y ∩ M).card < Y.card := card_lt_card
      ⟨inter_subset_left,fun h => out Y y (Subset.trans h inter_subset_right)⟩
    have le : ((Y ∩ M).card : ℤ) + 1 ≤ Y.card := by omega
    apply le_trans _ (cost Y y)
    simp only [mem_inter,hx,and_true]
    split <;> linarith only [le,mul_le_mul_of_nonneg_left le rp.le]

set_option maxHeartbeats 800000 in
private theorem low_rank
    (P D : Finset (Finset α)) (M : Finset α) (G : Finset α → Finset (Finset (Fin 3)))
    (hd : D ⊆ P) (hm : M ∈ D)
    (regular : ∀ Y ∈ P, univ ∈ G Y ∧ (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y) ∧
      (∅ ∈ G Y ↔ Y ∈ D) ∧ ((∃ i : Fin 3, {i} ∈ G Y) → 2 ≤ Y.card))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0)
    (badOut : ∀ x ∈ M, (∑ Y ∈ P, if x ∈ Y then (∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * (Y.card : ℤ)
        else -((∑ X ∈ G Y, (X.card : ℤ)) + (G Y).card * ((Y.card : ℤ) + 1))) < 0)
    (sub : ∀ Y ∈ D, Y ⊆ M)
    (join : ∀ Y ∈ D, Y.Nonempty → ∀ Z ∈ D, Z.Nonempty → Y ≠ Z → Y ∪ Z = M)
    (extend : ∀ Y ∈ P, ∀ Z ∈ D, Y ⊆ Z → ∀ i : Fin 3, {i} ∈ G Y → {i} ∈ G Z)
    (joinS : ∀ Y ∈ P, ∀ Z ∈ P, Y ∪ Z ∈ P ∧
       (∀ i : Fin 3, {i} ∈ G Y → ({i} ∈ G Z ∨ Z ∈ D) → {i} ∈ G (Y ∪ Z)))
    (full : ∀ i : Fin 3, {i} ∈ G M) : False := by
  classical
  let K := D.filter fun Y => (G Y).card = 3 ∧ ∃ i : Fin 3, {i} ∈ G Y
  have hk : K ⊆ D := filter_subset _ _
  have pos (Y) (hy : Y ∈ K) : Y.Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      ((regular _ (hd (hk hy))).2.2.2 (mem_filter.mp hy).2.2))
  have large (Y) (hy : Y ∈ P) (f : ∀ i : Fin 3, {i} ∈ G Y) : 2 ≤ Y.card :=
    (regular _ hy).2.2.2 ⟨0, f 0⟩
  have rich_not_thin (Y) (hy : Y ∈ K) (f : ∀ i : Fin 3, {i} ∈ G Y) : False := by
    obtain ⟨ht,hj,he,_⟩ := regular Y (hd (hk hy))
    have a := (tables (G Y) ht hj).2 (he.mpr (hk hy))
    have g : ((G Y).card : ℤ) = 8 := (a.1 f).2.2.1
    have h := (mem_filter.mp hy).2.1
    omega
  by_cases kh : K.Nonempty
  · obtain ⟨A,hA⟩ := kh
    have notin : M ∉ K := fun h => rich_not_thin _ h full
    have proper : A ⊂ M := ⟨sub _ (hk hA), fun h =>
      notin (Subset.antisymm (sub _ (hk hA)) h ▸ hA)⟩
    obtain ⟨x,hx,xA⟩ := (ssubset_iff_of_subset proper.1).mp proper
    have hit (Y) (hy : Y ∈ D) (hn : Y.Nonempty) (ne : Y ≠ A) : x ∈ Y := by
      have h : x ∈ Y ∪ A := by rw [join Y hy hn A (hk hA) (pos A hA) ne]; exact hx
      exact (mem_union.mp h).resolve_right xA
    let r : ℤ := max 2 (K.card : ℤ)
    have par : 2 ≤ r ∧ (2 : ℤ) = 2 := ⟨le_max_left _ _,rfl⟩
    have allow : 2 * (K.card : ℤ) ≤ 2*r := by unfold r; omega
    let E := P.filter fun Y => ¬Y ⊆ M ∧ ∀ i : Fin 3, {i} ∈ G Y
    have ext (Y) (hy : Y ∈ E) : Y ∈ P ∧ Y ∉ D ∧ ∀ i : Fin 3, {i} ∈ G Y := by
      obtain ⟨p,h,g⟩ := mem_filter.mp hy
      exact ⟨p,fun y => h (sub Y y),g⟩
    have size (X) (hxP : X ∈ P) (_hxD : X ∉ D) (notE : X ∉ E) (rich : ∀ i : Fin 3, {i} ∈ G X) :
        r ≤ X.card := by
      have lb := large X hxP rich
      by_contra! lt
      have many : X.card < K.card := by unfold r at lt; omega
      have contained : X ⊆ M := by
        by_contra hn
        exact notE (mem_filter.mpr ⟨hxP,hn,rich⟩)
      have miss (Y) (hy : Y ∈ K) : ¬ X ⊆ Y := by
        intro le
        apply rich_not_thin _ hy
        intro i
        exact extend X hxP Y (hk hy) le i (rich i)
      exact many.not_ge (thin_count K M X contained miss
        (fun Y hy Z hz ne => join Y (hk hy) (pos _ hy) Z (hk hz) (pos _ hz) ne))
    obtain ⟨v,neg,top,out,cost,big,thin,lost,base⟩ :=
      full_score P D M G hd hm regular bad badOut full x hx r 2 par E ext size
    have push (Y) (hy : Y ∈ E) (Z) (hz : Z ∈ D) : Y ∪ Z ∈ E := by
      obtain ⟨py,ny,gy⟩ := mem_filter.mp hy
      obtain ⟨p,g⟩ := joinS Y py Z (hd hz)
      exact mem_filter.mpr ⟨p, fun h => ny (Subset.trans subset_union_left h),
        fun i => g i (gy i) (Or.inr hz)⟩
    have paid : 0 ≤ ∑ Y ∈ E, v Y := by
      apply escape_all E K M (fun _ h => (mem_filter.mp h).2.1) _
        (fun Y hy => push Y hy M hm) (fun Y hy Z hz => push Y hy Z (hk hz)) _
        (fun Y hy Z hz ne => join Y (hk hy) (pos _ hy) Z (hk hz) (pos _ hz) ne)
        x hx r rfl v cost
      · intro Y hy Z hz
        obtain ⟨py,ny,gy⟩ := mem_filter.mp hy
        obtain ⟨pz,_,gz⟩ := mem_filter.mp hz
        obtain ⟨p,g⟩ := joinS Y py Z pz
        exact mem_filter.mpr ⟨p, fun h => ny (Subset.trans subset_union_left h),
          fun i => g i (gy i) (Or.inl (gz i))⟩
      · intro Y hy
        exact ⟨sub _ (hk hy),fun h => notin (Subset.antisymm (sub _ (hk hy)) h ▸ hy)⟩
    have rest : D ⊆ P \ E := fun Y hy => mem_sdiff.mpr
      ⟨hd hy,fun h => (ext Y h).2.1 hy⟩
    have total := thin_budget (P \ E) D K M A rest hk hm notin hA sub r 2
      (by omega) (by decide) allow x xA hit v top
      (fun Y h nd => out Y (mem_sdiff.mp h).1 nd (mem_sdiff.mp h).2)
      big thin lost (fun Y h miss => (base Y h miss).1)
    have ep : E ⊆ P := filter_subset _ _
    exact neg.not_ge (by rw [← sum_sdiff ep]; exact add_nonneg total paid)
  · obtain ⟨Y,hy,act,missing⟩ := forced P D G regular bad 0
    have ym : Y ≠ M := by rintro rfl; exact missing (full 0)
    obtain ⟨B,hB,maxB⟩ := (D.erase M).exists_max_image card ⟨Y,mem_erase.mpr ⟨ym,hy⟩⟩
    have high (Z) (hz : Z ∈ D) (ne : Z ≠ M) : Z.card ≤ B.card :=
      maxB _ (mem_erase.mpr ⟨ne,hz⟩)
    have posB : 0 < B.card := lt_of_lt_of_le (by decide : 0 < 2)
      (((regular _ (hd hy)).2.2.2 act).trans (high Y hy ym))
    obtain ⟨x,hx⟩ := card_pos.mp posB
    obtain ⟨bm,hb⟩ := mem_erase.mp hB
    obtain ⟨v,neg,top,out,_,big,_,_,base⟩ :=
      full_score P D M G hd hm regular bad badOut full x (sub _ hb hx) 2 2 (by decide) ∅ (by simp)
        (fun Z hz _ _ f => by exact_mod_cast large Z hz f)
    exact (neg.not_ge (thick_budget P D M B hd hm hb bm sub high join x hx v top (fun Z h d => out Z h d (notMem_empty _))
      (fun Z hz hit => big Z hz hit (fun h => kh ⟨Z,h⟩))
      (fun Z hz miss => ⟨(base Z hz miss).1, (base Z hz miss).2 rfl⟩))).elim

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
private theorem large_table :
    ∀ a : Fin 3, ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ X ∈ G, ∀ Z ∈ G, X ∪ Z ∈ G) →
      (∅ ∈ G → {a} ∉ G) →
      let C : ℤ := ∑ X ∈ G, ∑ i : Fin 3, (if i = a then (1 : ℤ) else 12) *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))
      let S : ℤ := ∑ X ∈ G, ∑ i : Fin 3, (if i = a then (1 : ℤ) else 12) *
        (if i ∈ X then (1 : ℤ) else -1)
      (∅ ∈ G → (∀ i : Fin 3, i ≠ a → {i} ∈ G) → 47 ≤ C ∧ 21 ≤ S) ∧
      ((0 ≤ C ∧ 0 ≤ S) ∨ (C = 36 ∧ S = -1 ∧ ∅ ∈ G ∧ G.card = 3) ∨
        (C = -6 ∧ S = 3 ∧ {a} ∈ G)) := by
  intro a
  fin_cases a <;> dsimp only <;> decide +kernel

set_option maxHeartbeats 600000 in
private theorem large_mass
    (P D : Finset (Finset α)) (M : Finset α) (G : Finset α → Finset (Finset (Fin 3)))
    (hd : D ⊆ P) (hm : M ∈ D)
    (regular : ∀ Y ∈ P, univ ∈ G Y ∧ (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y) ∧
      (∅ ∈ G Y ↔ Y ∈ D) ∧ ((∃ i : Fin 3, {i} ∈ G Y) → 2 ≤ Y.card))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0)
    (a : Fin 3) (absent : ∀ Y ∈ D, {a} ∉ G Y)
    (other : ∀ i : Fin 3, i ≠ a → {i} ∈ G M) :
    21 * M.card + 47 < ∑ Y ∈ D, (Y.card - 36) := by
  let w (i : Fin 3) : ℤ := if i = a then 1 else 12
  let cost (Y : Finset α) : ℤ := (if Y = M then 21 * (Y.card : ℤ) + 47 else 0) -
      (if Y ∈ D then ((Y.card - 36 : ℕ) : ℤ) else 0)
  have neg : (∑ Y ∈ P, cost Y) < 0 := by
    apply lt_of_le_of_lt _ (weighted_sum_negative P G bad w (by intro i; unfold w; split <;> decide))
    apply sum_le_sum
    intro Y hy
    obtain ⟨ht,hj,he,hsize⟩ := regular Y hy
    let C : ℤ := ∑ X ∈ G Y, ∑ i : Fin 3, w i *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))
    let S : ℤ := ∑ X ∈ G Y, ∑ i : Fin 3, w i * (if i ∈ X then (1 : ℤ) else -1)
    have t : (∅ ∈ G Y → (∀ i : Fin 3, i ≠ a → {i} ∈ G Y) → 47 ≤ C ∧ 21 ≤ S) ∧
        ((0 ≤ C ∧ 0 ≤ S) ∨ (C = 36 ∧ S = -1 ∧ ∅ ∈ G Y ∧ (G Y).card = 3) ∨
          (C = -6 ∧ S = 3 ∧ {a} ∈ G Y)) :=
      large_table a (G Y) ht hj (fun h => absent Y (he.mp h))
    rw [weighted_affine]
    change cost Y ≤ C + S * Y.card
    unfold cost
    by_cases h : Y = M
    · subst Y
      rw [if_pos rfl, if_pos hm]
      obtain ⟨c,s⟩ := t.1 (he.mpr hm) other
      linarith only [c,mul_le_mul_of_nonneg_right s (Int.natCast_nonneg M.card),
        Int.natCast_nonneg (M.card - 36)]
    rw [if_neg h]
    rcases t.2 with (⟨c,s⟩|⟨c,s,h0,_⟩|⟨c,s,ha⟩)
    · exact le_trans (sub_nonpos.mpr (by split <;> positivity))
        (add_nonneg c (mul_nonneg s (Int.natCast_nonneg _)))
    · rw [if_pos (he.mp h0),c,s]
      omega
    · have := hsize ⟨a,ha⟩
      rw [c,s]
      split <;> omega
  have e : P.filter (· ∈ D) = D := by ext Y; exact mem_filter.trans ⟨And.right, fun h => ⟨hd h,h⟩⟩
  unfold cost at neg
  rw [sum_sub_distrib, sum_ite_eq', if_pos (hd hm), ← sum_filter, e] at neg
  exact_mod_cast sub_neg.mp neg

omit [DecidableEq α] in
private theorem all_labels
    (P : Finset (Finset α)) (G : Finset α → Finset (Finset (Fin 3)))
    (reg : ∀ Y ∈ P, univ ∈ G Y ∧ (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y))
    (bad : ∀ i : Fin 3, (∑ Y ∈ P, ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0) (a : Fin 3) :
    ∃ Y ∈ P, {a} ∈ G Y := by
  let w (i : Fin 3) : ℤ := if i = a then 0 else 1
  have test : ∀ j : Fin 3, ∀ g : Finset (Finset (Fin 3)),
      univ ∈ g → (∀ X ∈ g, ∀ Z ∈ g, X ∪ Z ∈ g) → {j} ∉ g →
      0 ≤ (∑ X ∈ g, ∑ i : Fin 3, (if i = j then (0 : ℤ) else 1) *
        (if i ∈ X then (X.card : ℤ) else -((X.card : ℤ) + 1))) ∧
      0 ≤ (∑ X ∈ g, ∑ i : Fin 3, (if i = j then (0 : ℤ) else 1) *
        (if i ∈ X then (1 : ℤ) else -1)) := by
    intro j
    fin_cases j <;> decide +kernel
  have neg : (∑ Y ∈ P, ∑ i : Fin 3, w i * ∑ X ∈ G Y, if i ∈ X then (X.card : ℤ) + Y.card
          else -((X.card : ℤ) + Y.card + 1)) < 0 := by
    rw [sum_comm]
    apply sum_neg'
    · intro i _
      rw [← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold w; split <;> decide) (bad i).le
    · obtain ⟨i,hi⟩ := exists_ne a
      refine ⟨i, mem_univ _, ?_⟩
      rw [← mul_sum]
      simpa [w,hi] using bad i
  by_contra! no
  apply neg.not_ge
  apply sum_nonneg
  intro Y hy
  obtain ⟨c,s⟩ := test a (G Y) (reg Y hy).1 (reg Y hy).2 (no Y hy)
  simp only [mul_sum]
  rw [sum_comm]
  exact local_linear w _ _ c s

set_option maxHeartbeats 1000000 in
/-- The maximum member avoiding W has two strict nonempty predecessors.
All labels occur in singleton traces, and at least two occur at the maximum. -/
private theorem structure_of_failure
    (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (fail : ∀ x : α, (∑ A ∈ F.filter (x ∈ ·), A.card) <
      ∑ A ∈ F.filter (x ∉ ·), (A.card + 1))
    (W : Finset α) (hw : W ∈ F) (hW : W.card = 3) :
    (∀ p ∈ W, ∃ Y ∈ F, Disjoint Y W ∧ insert p Y ∉ F ∧ ∃ q ∈ W, insert q Y ∈ F) ∧
    ∃ M, M ∈ F ∧ Disjoint M W ∧ (∀ Y ∈ F, Disjoint Y W → Y ⊆ M) ∧
      (∃ A ∈ F, ∃ B ∈ F, A.Nonempty ∧ A ⊂ B ∧ B ⊂ M) ∧
      ((∀ p ∈ W, insert p M ∈ F) ∨
        (∃ a ∈ W, insert a M ∉ F ∧ (∀ i ∈ W, i ≠ a → insert i M ∈ F) ∧
          (∃ X ∈ F, X ∩ W = {a}) ∧
          21 * M.card + 47 < (∑ Y ∈ F.filter (fun Y => Disjoint Y W), (Y.card - 36)) ∧
          ∀ x ∈ M, 20 * M.card + 56 <
            6 * ∑ Y ∈ (F.filter (fun Y => Disjoint Y W)).filter (x ∉ ·), Y.card)) := by
  classical
  let D := F.filter fun Y => Disjoint Y W
  let P := F.image fun A => A \ W
  let e := (W.equivFinOfCardEq hW).symm
  let emb : Fin 3 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨G,g,bad,outside⟩ := decompose F closed fail W hW hw
  have hd : D ⊆ P := by
    intro Y hy
    obtain ⟨y,d⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨Y,y,sdiff_eq_self_of_disjoint d⟩
  have single (Y) (hy : Y ∈ P) (i : Fin 3) : {i} ∈ G Y ↔ insert (emb i) Y ∈ F := by
    simpa [emb,e] using (g Y hy).2.2.2 {i}
  have regular (Y) (hy : Y ∈ P) : univ ∈ G Y ∧
      (∀ C ∈ G Y, ∀ B ∈ G Y, C ∪ B ∈ G Y) ∧
      (∅ ∈ G Y ↔ Y ∈ D) ∧ ((∃ i : Fin 3, {i} ∈ G Y) → 2 ≤ Y.card) := by
    obtain ⟨dj,top,uc,iffm⟩ := g Y hy
    refine ⟨top,uc,?_,?_⟩
    · simpa [D,dj] using iffm ∅
    · rintro ⟨i,hi⟩
      have c := minimum _ ((single Y hy i).mp hi) (insert_nonempty _ _)
      have nh : emb i ∉ Y := fun h => disjoint_left.mp dj h (e i).property
      rw [card_insert_of_notMem nh] at c
      omega
  have joinS (Y) (hy : Y ∈ P) (Z) (hz : Z ∈ P) : Y ∪ Z ∈ P ∧
       (∀ i : Fin 3, {i} ∈ G Y → ({i} ∈ G Z ∨ Z ∈ D) → {i} ∈ G (Y ∪ Z)) := by
    have j : Y ∪ Z ∈ P := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hy
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨A ∪ B,closed A hA B hB,union_sdiff_distrib _ _ _⟩
    refine ⟨j,?_⟩
    intro i yi zi
    apply (single _ j i).mpr
    have h := (single Y hy i).mp yi
    rcases zi with z|z
    · have eq : insert (emb i) (Y ∪ Z) = insert (emb i) Y ∪ insert (emb i) Z := by
        ext; simp
      rw [eq]
      exact closed _ h _ ((single Z hz i).mp z)
    · rw [← insert_union]
      exact closed _ h _ (mem_filter.mp z).1
  have extend (Y) (hy : Y ∈ P) (Z) (hz : Z ∈ D) (sub : Y ⊆ Z) (i : Fin 3) (iy : {i} ∈ G Y) :
      {i} ∈ G Z := by
    have h := (joinS Y hy Z (hd hz)).2 i iy (Or.inr hz)
    rwa [union_eq_right.mpr sub] at h
  have force := forced P D G regular bad
  constructor
  · intro p hp
    let a := e.symm ⟨p,hp⟩
    have ea : emb a = p := congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)
    obtain ⟨Y,hy,⟨i,iq⟩,no⟩ := force a
    obtain ⟨y,d⟩ := mem_filter.mp hy
    exact ⟨Y,y,d,by rw [← ea]; exact mt (single _ (hd hy) a).mpr no,
      emb i, (e i).property, (single _ (hd hy) i).mp iq⟩
  obtain ⟨Y,hy,⟨i,yi⟩,_⟩ := force 0
  obtain ⟨Z,hz,⟨j,zj⟩,zi⟩ := force i
  have ij : i ≠ j := by rintro rfl; contradiction
  obtain ⟨M,hm,largest⟩ := D.exists_max_image card ⟨Y,hy⟩
  have uc (A) (ha : A ∈ D) (B) (hb : B ∈ D) : A ∪ B ∈ D := by
    obtain ⟨a,da⟩ := mem_filter.mp ha
    obtain ⟨b,db⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨closed _ a _ b,disjoint_union_left.mpr ⟨da,db⟩⟩
  have sub (A) (ha : A ∈ D) : A ⊆ M := by
    have eq : M = M ∪ A := eq_of_subset_of_card_le subset_union_left (largest _ (uc M hm A ha))
    exact Subset.trans subset_union_right (subset_of_eq eq.symm)
  obtain ⟨m,dj⟩ := mem_filter.mp hm
  have out := fun x (hx : x ∈ M) => outside x (disjoint_left.mp dj hx)
  have im := extend Y (hd hy) M hm (sub Y hy) i yi
  have jm := extend Z (hd hz) M hm (sub Z hz) j zj
  have nM : M.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    ((regular _ (hd hm)).2.2.2 ⟨i,im⟩))
  have other (a : Fin 3) (ha : {a} ∉ G M) (k : Fin 3) (ne : k ≠ a) : {k} ∈ G M := by
    have ai : i ≠ a := by rintro rfl; contradiction
    have aj : j ≠ a := by rintro rfl; contradiction
    have h : k = i ∨ k = j := by omega
    rcases h with rfl|rfl <;> assumption
  have absent (a : Fin 3) (ha : {a} ∉ G M) (B) (hb : B ∈ D) : {a} ∉ G B :=
    fun h => ha (extend B (hd hb) M hm (sub B hb) a h)
  have misses (a) (ha : {a} ∉ G M) :=
    many_misses P D M G hd hm regular bad out a (absent a ha) (other a ha)
  refine ⟨M,m,dj,fun A ha da => sub A (mem_filter.mpr ⟨ha,da⟩),?_,?_⟩
  · by_contra no
    have join (A) (ha : A ∈ D) (na : A.Nonempty) (B) (hb : B ∈ D) (nb : B.Nonempty)
        (ne : A ≠ B) : A ∪ B = M := by
      by_contra diff
      have u := uc A ha B hb
      have us : A ∪ B ⊂ M := ⟨sub _ u,fun h => diff (Subset.antisymm (sub _ u) h)⟩
      have equal (C) (hc : C ∈ D) (nc : C.Nonempty) (le : C ⊆ A ∪ B) : C = A ∪ B := by
        by_contra neq
        exact no ⟨C,(mem_filter.mp hc).1,_,(mem_filter.mp u).1,nc,
          ⟨le,fun h => neq (Subset.antisymm le h)⟩,us⟩
      exact ne ((equal A ha na subset_union_left).trans (equal B hb nb subset_union_right).symm)
    by_cases full : ∀ i : Fin 3, {i} ∈ G M
    · exact low_rank P D M G hd hm regular bad out sub join extend joinS full
    · push Not at full
      obtain ⟨a,ha⟩ := full
      obtain ⟨x,hx⟩ := nM
      have := misses a ha x hx
      have := low_omissions D M sub join x hx
      omega
  · by_cases full : ∀ i : Fin 3, {i} ∈ G M
    · left
      intro p hp
      have h : emb (e.symm ⟨p,hp⟩) = p := congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)
      rw [← h]
      exact (single M (hd hm) _).mp (full _)
    · right
      push Not at full
      obtain ⟨a,ha⟩ := full
      obtain ⟨B,hB,b⟩ := all_labels P G (fun y h => ⟨(regular y h).1,(regular y h).2.1⟩) bad a
      refine ⟨emb a,(e a).property,mt (single _ (hd hm) a).mpr ha,?_,?_,
        large_mass P D M G hd hm regular bad a (absent a ha) (other a ha),misses a ha⟩
      · intro p hp ne
        let k := e.symm ⟨p,hp⟩
        have ek : emb k = p := congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)
        have neq : k ≠ a := fun k' => ne (ek.symm.trans (congrArg emb k'))
        rw [← ek]
        exact (single M (hd hm) k).mp (other a ha k neq)
      · refine ⟨insert (emb a) B,(single B hB a).mp b,?_⟩
        ext p
        have h : p ∈ B → p ∉ W := fun hp => disjoint_left.mp (g B hB).1 hp
        have h' : p = emb a → p ∈ W := by rintro rfl; exact (e a).property
        simp only [mem_inter,mem_insert,mem_singleton]
        tauto

private theorem private_excluded (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (fail : ∀ x : α, (∑ A ∈ F.filter (x ∈ ·), A.card) <
      ∑ A ∈ F.filter (x ∉ ·), (A.card + 1)) :
    ¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B) := by
  rintro ⟨B,hb,k,hk,d⟩
  let S := F.filter (k ∉ ·)
  have h (A) (ha : A ∈ S) : Disjoint A B := d A (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have undo (A) (ha : A ∈ S) : (A ∪ B) \ B = A := by
    simp [union_sdiff_distrib,sdiff_eq_self_of_disjoint (h A ha)]
  have inj : Set.InjOn (fun A => A ∪ B) ↑S := by
    intro A ha C hc e
    exact (undo _ ha).symm.trans ((congrArg (· \ B) e).trans (undo _ hc))
  have sub : S.image (· ∪ B) ⊆ F.filter (k ∈ ·) := by
    intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨closed A (mem_filter.mp ha).1 B hb,mem_union.mpr (Or.inr hk)⟩
  apply (fail k).not_ge
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := card) sub (fun _ _ _ => Nat.zero_le _))
  rw [sum_image inj]
  apply sum_le_sum
  intro A ha
  rw [card_union_of_disjoint (h A ha)]
  exact Nat.add_le_add_left (card_pos.mpr ⟨k,hk⟩) _

private theorem almost (F : Finset (Finset α)) (Y : Finset α) (k : α)
    (fail : (∑ A ∈ F.filter (k ∈ ·), A.card) < ∑ A ∈ F.filter (k ∉ ·), (A.card + 1))
    (drop : (∑ A ∈ (F.erase Y).filter (k ∉ ·), (A.card + 1)) ≤
      ∑ A ∈ (F.erase Y).filter (k ∈ ·), A.card) :
    k ∉ Y ∧ (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
      (∑ A ∈ F.filter (k ∈ ·), A.card) + Y.card + 1 := by
  have le : (∑ A ∈ (F.erase Y).filter (k ∈ ·), A.card) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _)) (fun _ _ _ => Nat.zero_le _)
  have d := drop.trans le
  have eq : (F.erase Y).filter (k ∉ ·) = (F.filter (k ∉ ·)).erase Y := by
    ext; simp; tauto
  rw [eq] at d
  have y : Y ∈ F.filter (k ∉ ·) := by
    by_contra h
    rw [erase_eq_of_notMem h] at d
    exact fail.not_ge d
  refine ⟨(mem_filter.mp y).2, ?_⟩
  rw [← sum_erase_add _ _ y]
  omega

/-- Every triple has a complete cube above its largest disjoint member. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 9 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    (∀ Y ∈ F, (∀ A ∈ F.erase Y, ∀ B ∈ F.erase Y, A ∪ B ∈ F.erase Y) →
      (∃ B ∈ F.erase Y, B.card = 3) → (∀ i : Fin n, ∃ A ∈ F.erase Y, i ∈ A) →
      ∃ k ∉ Y, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
        (∑ A ∈ F.filter (k ∈ ·), A.card) + Y.card + 1) →
    (∀ W ∈ F, W.card = 3 →
      (∀ p ∈ W, ∃ Y ∈ F, Disjoint Y W ∧ insert p Y ∉ F ∧ ∃ q ∈ W, insert q Y ∈ F) ∧
      ∃ M, M ∈ F ∧ Disjoint M W ∧ (∀ Y ∈ F, Disjoint Y W → Y ⊆ M) ∧
        (∃ A ∈ F, ∃ B ∈ F, A.Nonempty ∧ A ⊂ B ∧ B ⊂ M) ∧
        (∀ p ∈ W, insert p M ∈ F)) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

/-- A singleton is missing at the maximum for some triple. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 9 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    (∀ Y ∈ F, (∀ A ∈ F.erase Y, ∀ B ∈ F.erase Y, A ∪ B ∈ F.erase Y) →
      (∃ B ∈ F.erase Y, B.card = 3) → (∀ i : Fin n, ∃ A ∈ F.erase Y, i ∈ A) →
      ∃ k ∉ Y, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
        (∑ A ∈ F.filter (k ∈ ·), A.card) + Y.card + 1) →
    (∀ W ∈ F, W.card = 3 →
      (∀ p ∈ W, ∃ Y ∈ F, Disjoint Y W ∧ insert p Y ∉ F ∧ ∃ q ∈ W, insert q Y ∈ F) ∧
      ∃ M, M ∈ F ∧ Disjoint M W ∧ (∀ Y ∈ F, Disjoint Y W → Y ⊆ M) ∧
        (∃ A ∈ F, ∃ B ∈ F, A.Nonempty ∧ A ⊂ B ∧ B ⊂ M)) →
    (∃ W ∈ F, W.card = 3 ∧ ∃ M, M ∈ F ∧ Disjoint M W ∧ (∀ Y ∈ F, Disjoint Y W → Y ⊆ M) ∧
        (∃ a ∈ W, insert a M ∉ F ∧ (∀ i ∈ W, i ≠ a → insert i M ∈ F) ∧
          (∃ X ∈ F, X ∩ W = {a}) ∧
          21 * M.card + 47 < (∑ Y ∈ F.filter (fun Y => Disjoint Y W), (Y.card - 36)) ∧
          ∀ x ∈ M, 20 * M.card + 56 <
            6 * ∑ Y ∈ (F.filter (fun Y => Disjoint Y W)).filter (x ∉ ·), Y.card)) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1_H2_R1.H1 := by
  classical
  intro h1 h2 n F₀ hn cover₀ uc₀ _ min₀ triple₀
  by_contra! neg₀
  let failed (F : Finset (Finset (Fin n))) : Prop :=
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    (∃ B ∈ F, B.card = 3) ∧
    (∀ i : Fin n, (∑ A ∈ F.filter (i ∈ ·), A.card) <
      ∑ A ∈ F.filter (i ∉ ·), (A.card + 1))
  let candidates := F₀.powerset.filter failed
  have exists_bad : candidates.Nonempty :=
    ⟨F₀, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), cover₀,uc₀,triple₀,neg₀⟩⟩
  obtain ⟨F,hF,least⟩ := candidates.exists_min_image card exists_bad
  obtain ⟨sub,cover,uc,triple,fail⟩ := mem_filter.mp hF
  have incl := mem_powerset.mp sub
  have minimum := fun A (h : A ∈ F) => min₀ A (incl h)
  have priv := private_excluded F uc fail
  have critical : (∀ Y ∈ F, (∀ A ∈ F.erase Y, ∀ B ∈ F.erase Y, A ∪ B ∈ F.erase Y) →
      (∃ B ∈ F.erase Y, B.card = 3) → (∀ i : Fin n, ∃ A ∈ F.erase Y, i ∈ A) →
      ∃ k ∉ Y, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
        (∑ A ∈ F.filter (k ∈ ·), A.card) + Y.card + 1) := by
    intro Y hy cl t c
    have better : ∃ k : Fin n, (∑ A ∈ (F.erase Y).filter (k ∉ ·), (A.card + 1)) ≤
        ∑ A ∈ (F.erase Y).filter (k ∈ ·), A.card := by
      by_contra! notbetter
      have found : F.erase Y ∈ candidates := mem_filter.mpr
        ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) incl), c,cl,t,notbetter⟩
      exact (card_erase_lt_of_mem hy).not_ge (least _ found)
    obtain ⟨k,hk⟩ := better
    exact ⟨k,almost F Y k (fail k) hk⟩
  have structureW := structure_of_failure F uc minimum fail
  have witness :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
    by_cases sparseCase : ∃ W ∈ F, W.card = 3 ∧ ∃ M, M ∈ F ∧ Disjoint M W ∧ (∀ Y ∈ F, Disjoint Y W → Y ⊆ M) ∧
        (∃ a ∈ W, insert a M ∉ F ∧ (∀ i ∈ W, i ≠ a → insert i M ∈ F) ∧
          (∃ X ∈ F, X ∩ W = {a}) ∧
          21 * M.card + 47 < (∑ Y ∈ F.filter (fun Y => Disjoint Y W), (Y.card - 36)) ∧
          ∀ x ∈ M, 20 * M.card + 56 <
            6 * ∑ Y ∈ (F.filter (fun Y => Disjoint Y W)).filter (x ∉ ·), Y.card)
    · apply h2 n F hn cover uc priv minimum triple critical _ sparseCase
      intro W hw w3
      obtain ⟨labels,M,hm,dj,subM,chain,_⟩ := structureW W hw w3
      exact ⟨labels,M,hm,dj,subM,chain⟩
    · apply h1 n F hn cover uc priv minimum triple critical
      intro W hw w3
      obtain ⟨labels,M,hm,dj,subM,chain,cases⟩ := structureW W hw w3
      refine ⟨labels,M,hm,dj,subM,chain,cases.resolve_right ?_⟩
      exact fun p => sparseCase ⟨W,hw,w3,M,hm,dj,subM,p⟩
  obtain ⟨k,hk⟩ := witness
  exact (fail k).not_ge hk

end OMA.R_mo_490051_R1_H2_R1_H1_R2
