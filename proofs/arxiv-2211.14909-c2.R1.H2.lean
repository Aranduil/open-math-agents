import OMAReductions.R_arxiv_2211_14909_c2_R1

open OMA.S_arxiv_2211_14909_c2

theorem OMA.solution : OMA.R_arxiv_2211_14909_c2_R1.H2 := by
  intro n hn
  unfold P
  let bar : Finset (ℤ × ℤ) := (Finset.range n).image fun k : ℕ => ((k : ℤ), (0 : ℤ))
  have hcard : bar.card = n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro a b hab
      exact Int.ofNat.inj (congrArg Prod.fst hab)
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ bar := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hnorm : ∀ c ∈ bar, 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1) := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact Or.inr ⟨rfl, Int.natCast_nonneg k⟩
  have hreach0 : ∀ k : ℕ, (hk : k < n) →
      (grid.induce (bar : Set (ℤ × ℤ))).Reachable
        ⟨((0 : ℤ), (0 : ℤ)), h0⟩
        ⟨((k : ℤ), (0 : ℤ)), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : (grid.induce (bar : Set (ℤ × ℤ))).Adj
          ⟨((k : ℤ), (0 : ℤ)), Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩⟩
          ⟨(((k + 1 : ℕ) : ℤ), (0 : ℤ)), Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk, rfl⟩⟩ := by
        refine ⟨?_, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        · intro h
          have hv : (k : ℤ) = ((k + 1 : ℕ) : ℤ) := congrArg (fun p => p.1) h
          omega
        · change (((k + 1 : ℕ) : ℤ) - (k : ℤ)) = 1
          push_cast; ring
      exact hprev.trans hadj.reachable
  have hconn : (grid.induce (bar : Set (ℤ × ℤ))).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨((0 : ℤ), (0 : ℤ)), h0⟩⟩ }
    intro a b
    obtain ⟨ka, hka, hpa⟩ := Finset.mem_image.mp a.property
    obtain ⟨kb, hkb, hpb⟩ := Finset.mem_image.mp b.property
    have ha : a = ⟨((ka : ℤ), (0 : ℤ)), Finset.mem_image.mpr ⟨ka, hka, rfl⟩⟩ := Subtype.ext hpa.symm
    have hb : b = ⟨((kb : ℤ), (0 : ℤ)), Finset.mem_image.mpr ⟨kb, hkb, rfl⟩⟩ := Subtype.ext hpb.symm
    rw [ha, hb]
    exact (hreach0 ka (Finset.mem_range.mp hka)).symm.trans (hreach0 kb (Finset.mem_range.mp hkb))
  have hfin : Finite {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S} := by
    let box : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).product (Finset.Icc (0 : ℤ) (n : ℤ))
    have hsub : ∀ S : Finset (ℤ × ℤ), S.card = n ∧ IsPoly S → S ⊆ box := by
      rintro S ⟨hS_card, hS0, hSn, hSc⟩
      intro c hc
      obtain ⟨w0⟩ := hSc ⟨(0, 0), hS0⟩ ⟨c, hc⟩
      let w := w0.bypass
      have hwlen : w.length ≤ n := by
        have hlen1 : w.support.length = w.length + 1 := w.length_support
        have hlen2 : w.support.length ≤ Fintype.card {x : ℤ × ℤ // x ∈ S} :=
          w0.bypass_isPath.support_nodup.length_le_card
        have hcardS : Fintype.card {x : ℤ × ℤ // x ∈ S} = n := by
          rw [Fintype.card_coe, hS_card]
        omega
      have hstep : ∀ {a b : ℤ × ℤ}, grid.Adj a b → |b.1 - a.1| + |b.2 - a.2| = 1 := by
        intro a b hab
        rcases hab.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, sub_self, abs_zero, zero_add,
              show b.2 - a.2 = -(a.2 - b.2) by ring, h2]; norm_num
        · rw [h1, sub_self, abs_zero, add_zero,
              show b.1 - a.1 = -(a.1 - b.1) by ring, h2]; norm_num
        · rw [h1, sub_self, abs_zero, zero_add, h2]; norm_num
        · rw [h1, sub_self, abs_zero, add_zero, h2]; norm_num
      have hcoord : ∀ {u v : {x : ℤ × ℤ // x ∈ S}}
          (p : (grid.induce (S : Set (ℤ × ℤ))).Walk u v),
          |v.val.1 - u.val.1| + |v.val.2 - u.val.2| ≤ (p.length : ℤ) := by
        intro u v p
        induction p with
        | nil => simp
        | @cons x y z hxy rest ih =>
          have hs : |y.val.1 - x.val.1| + |y.val.2 - x.val.2| = 1 := hstep hxy
          have ht1 : |z.val.1 - x.val.1| ≤ |z.val.1 - y.val.1| + |y.val.1 - x.val.1| := by
            simpa using abs_add_le (z.val.1 - y.val.1) (y.val.1 - x.val.1)
          have ht2 : |z.val.2 - x.val.2| ≤ |z.val.2 - y.val.2| + |y.val.2 - x.val.2| := by
            simpa using abs_add_le (z.val.2 - y.val.2) (y.val.2 - x.val.2)
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      have hbd := hcoord w
      simp only [sub_zero] at hbd
      have hbd' : |c.1| + |c.2| ≤ n := le_trans hbd (by exact_mod_cast hwlen)
      have hpos := hSn c hc
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [neg_abs_le c.1, abs_nonneg c.2],
        by linarith [le_abs_self c.1, abs_nonneg c.2]⟩,
        Finset.mem_Icc.mpr ⟨by rcases hpos with hy | ⟨hy, _⟩ <;> omega,
        by linarith [le_abs_self c.2, abs_nonneg c.1]⟩⟩
    exact Finite.of_injective
      (fun S : {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S} =>
        (⟨S.val, Finset.mem_powerset.mpr (hsub S.val S.property)⟩ : {T // T ∈ box.powerset}))
      (fun a b hab => Subtype.ext (congrArg (Subtype.val : {T // T ∈ box.powerset} → Finset (ℤ × ℤ)) hab))
  exact Nat.card_pos_iff.mpr ⟨⟨⟨bar, hcard, h0, hnorm, hconn⟩⟩, hfin⟩
