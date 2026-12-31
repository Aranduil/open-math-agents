import FormalConjectures.ErdosProblems.«210»

/-
Kelly and Moser's seven-point example. Adapted from @Brian-Otten, @Vigants,
@MMexicann and @steveDOTdigital. Test incidence by finding a parameter t/6
in a finite range. The only ordinary pairs are among the three points of P.

For the converse, a line through five points would force at least three ordinary
lines in a pencil centered outside it. Otherwise the ordered-pair count shows
that the positive number of ordinary lines is divisible by three.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1768ec63ac0914afad12a19777f698a98ccdcb84/proofs/Erdos210.erdos_210.variants.seven.lean (via LTS Wiki)
-- Source: https://doi.org/10.4153/CJM-1958-024-6

open EuclideanGeometry Finset Erdos210


theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.seven := by
  classical
  refine le_antisymm ?_ ((le_f_iff (by simp)).2 fun s hs hc => ?_)
  · let P : Finset (ℤ × ℤ) := {(1,0), (0,1), (-1,-1)}
    let D := P ∪ {0, (-2,0), (0,-2), (2,2)}
    let g (p : ℤ × ℤ) : ℝ² := !₂[↑p.1, ↑p.2]
    have I : g.Injective := by intro i j; simp [g, Prod.ext_iff]
    refine (f_le (card_image_of_injective D I) fun h => triangle_not_collinear
      (h.subset (by simp [D,P,g,Set.insert_subset_iff]))).trans
        (card_le_card_of_surjOn (s := P.powersetCard 2)
          (fun p => affineSpan ℝ ↑(p.image g)) fun l hl => ?_)
    simp only [mem_coe, mem_ordinaryLines, mem_image] at hl
    obtain ⟨⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, n, rfl⟩, c⟩ := hl
    refine ⟨{i,j}, (by decide +kernel : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      #{k ∈ D | {t ∈ Icc (-12 : ℤ) 18 | t*(j.1-i.1) = 6*(k.1-i.1) ∧
        t*(j.2-i.2) = 6*(k.2-i.2)}.Nonempty} ≤ 2 → {i,j} ∈ P.powersetCard 2) i hi j hj
        (mt (congrArg g) n) ((card_le_card_of_injOn g (fun k hk => ?_) I.injOn).trans c.le),
      by simp⟩
    obtain ⟨hk,t,ht⟩ := mem_filter.1 hk
    obtain ⟨-, a, b⟩ := mem_filter.1 ht
    rify at a b
    exact mem_filter.2 ⟨mem_image_of_mem _ hk, mem_affineSpan_pair_iff_exists_lineMap_eq.2
      ⟨t/6, by ext x; fin_cases x <;> simp [g, AffineMap.lineMap_apply] <;> linarith⟩⟩
  · by_contra
    have := (ordinaryLines_nonempty hc).card_pos
    let l (p : ℝ² × ℝ²) := line[ℝ, p.1, p.2]
    have o : ordinaryLines s = {L ∈ s.offDiag.image l | #{z ∈ s | z ∈ L} = 2} := by
      ext
      simp [ordinaryLines, l, and_assoc]
    -- As in the incumbent, each line contributes w(w−1) ordered pairs.
    have d : 3 ∣ ∑ L ∈ s.offDiag.image l, (#{p ∈ s.offDiag | l p = L} +
        if #{z ∈ s | z ∈ L} = 2 then 1 else 0) := dvd_sum fun L H => by
      obtain ⟨a, _, r⟩ := mem_image.1 H
      have e : {p ∈ s.offDiag | l p = L} = offDiag {z ∈ s | z ∈ L} := by
        subst r
        ext
        simp [l]
        grind [left_mem_affineSpan_pair, right_mem_affineSpan_pair,
          affineSpan_pair_eq_of_mem_of_mem_of_ne]
      rw [e, offDiag_card]
      refine (by decide : ∀ k < 8, k ≠ 5 → 3 ∣ k*k-k + if k = 2 then 1 else 0) _
        ((card_filter_le ..).trans_lt (by lia)) fun F => ?_
      let U := {z ∈ s | z ∉ L}
      have : 5 + #U = 7 := F ▸ (card_filter_add_card_filter_not (· ∈ L)).trans hs
      obtain ⟨p,hp⟩ := card_pos.1 (by lia : 0 < #U)
      obtain ⟨ps, pL⟩ := mem_filter.1 hp
      let R a := line[ℝ, p, a]
      have K {a z} (ha : a ∈ L) (hz : z ∈ L) (h : z ∈ R a) : z = a :=
        of_not_not fun n => pL (affineSpan_pair_le_of_mem_of_mem hz ha
          (affineSpan_pair_eq_of_left_mem_of_ne h n ▸ left_mem_affineSpan_pair ..))
      -- Every nonordinary pencil line contains another point outside L.
      have := (card_le_card_of_injOn (s := {z ∈ s | z ∈ L})
        (t := U.image R ∪ ordinaryLines s) R
        (fun a ha => mem_union.2 <| or_iff_not_imp_left.2 fun Q => by
          obtain ⟨as, aL⟩ := mem_filter.1 ha
          have m : p ≠ a := by grind
          refine mem_ordinaryLines.2 ⟨⟨p, ps, a, as, m, rfl⟩, card_eq_two.2 ⟨p, a, m, ?_⟩⟩
          ext z
          have := @K a z aL
          simp [R,U] at Q this ⊢
          exact ⟨fun ⟨sz, zl⟩ => if f : z ∈ L then .inr (this f zl) else
            .inl (of_not_not fun d => Q z sz f (affineSpan_pair_eq_of_right_mem_of_ne zl d)),
            by rintro (rfl | rfl) <;> simp [*, left_mem_affineSpan_pair, right_mem_affineSpan_pair]⟩)
        fun a ha b hb e => K (mem_filter.1 hb).2 (mem_filter.1 ha).2
          (e.le (right_mem_affineSpan_pair ..))).trans (card_union_le ..)
      have := card_image_le (s := U) (f := R)
      lia
    rw [sum_add_distrib, ← card_eq_sum_card_image, offDiag_card, hs, ← card_filter, ← o] at d
    lia
