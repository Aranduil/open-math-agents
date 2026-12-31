import FormalConjectures.ErdosProblems.«772»

open Filter Finset AdditiveCombinatorics Real in
theorem OMA.solution : type_of% @Erdos772.erdos_772.variants.upper_bound := by
  classical
  refine ⟨8, fun k hk => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  set x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ); set a : ℕ := ⌈x⌉₊
  have hnx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ x := one_le_rpow hnx (by norm_num)
  have ha0 : 0 < a := Nat.ceil_pos.2 (by linarith)
  have ha1 : x ≤ a := Nat.le_ceil x
  have ha2 : (a : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hcube : x ^ 3 = n := by dsimp [x]; rw [← rpow_mul_natCast (Nat.cast_nonneg n), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, rpow_one]
  have hsqx : x ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by dsimp [x]; rw [← rpow_mul_natCast (Nat.cast_nonneg n), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
  have hsize : n ≤ a ^ 3 := by
    have : x ^ 3 ≤ (a : ℝ) ^ 3 := by gcongr
    rw [hcube] at this; exact_mod_cast this
  set B := 2 * a ^ 4 + 1
  let enc (p : Fin a × Fin (a ^ 2)) : ℕ := p.1.1 ^ 2 + B * (p.1.1 + B * (p.2.1 ^ 2 + B * p.2.1))
  have hs {l r s t : ℕ} (hl : l < B) (hr : r < B) (he : l + B * s = r + B * t) : l = r ∧ s = t := by
    have hlr : l = r := by simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using congrArg (· % B) he
    exact ⟨hlr, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel (hlr ▸ he))⟩
  have hp {i j k l : ℕ} (hs : i + j = k + l) (hq : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    have hp : i * j = k * l := by nlinarith [congrArg (· ^ 2) hs]
    have h0 : ((i : ℤ) - k) * ((i : ℤ) - l) = 0 := by
      have : (i : ℤ) + j = k + l := by exact_mod_cast hs
      have : (i : ℤ) * j = k * l := by exact_mod_cast hp
      nlinarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl ⟨by exact_mod_cast sub_eq_zero.1 h, by omega⟩
    · exact .inr ⟨by exact_mod_cast sub_eq_zero.1 h, by omega⟩
  have hr {p q u v : Fin a × Fin (a ^ 2)} (he : enc p + enc q = enc u + enc v) :
      ((p.1 = u.1 ∧ q.1 = v.1) ∨ (p.1 = v.1 ∧ q.1 = u.1)) ∧ ((p.2 = u.2 ∧ q.2 = v.2) ∨ (p.2 = v.2 ∧ q.2 = u.2)) := by
    have hlt {c d : ℕ} (hc : c ≤ a ^ 2) (hd : d ≤ a ^ 2) : c ^ 2 + d ^ 2 < B ∧ c + d < B := by
      have : c ^ 2 ≤ a ^ 4 := by nlinarith
      have : d ^ 2 ≤ a ^ 4 := by nlinarith
      have : 1 ≤ a ^ 2 := by nlinarith
      have : a ^ 2 ≤ a ^ 4 := by nlinarith
      exact ⟨by omega, by omega⟩
    have h1 (f : Fin a) : f.1 ≤ a ^ 2 := f.2.le.trans (by nlinarith)
    have h' : p.1.1 ^ 2 + q.1.1 ^ 2 + B * (p.1.1 + q.1.1 + B * (p.2.1 ^ 2 + q.2.1 ^ 2 + B * (p.2.1 + q.2.1))) =
        u.1.1 ^ 2 + v.1.1 ^ 2 + B * (u.1.1 + v.1.1 + B * (u.2.1 ^ 2 + v.2.1 ^ 2 + B * (u.2.1 + v.2.1))) := by convert he using 1 <;> dsimp [enc] <;> ring
    obtain ⟨hrq, h'⟩ := hs (hlt (h1 p.1) (h1 q.1)).1 (hlt (h1 u.1) (h1 v.1)).1 h'
    obtain ⟨hrs, h'⟩ := hs (hlt (h1 p.1) (h1 q.1)).2 (hlt (h1 u.1) (h1 v.1)).2 h'
    obtain ⟨hcq, hcs⟩ := hs (hlt p.2.2.le q.2.2.le).1 (hlt u.2.2.le v.2.2.le).1 h'
    simp only [Fin.ext_iff]; exact ⟨hp hrs hrq, hp hcs hcq⟩
  have hi : Function.Injective enc := fun p q h => by
    obtain ⟨h1, h2⟩ := hr (p := p) (q := p) (u := q) (v := q) (by rw [h])
    exact Prod.ext (h1.elim And.left And.left) (h2.elim And.left And.left)
  let A : Finset ℕ := univ.image enc
  have hAc : #A = a ^ 3 := by rw [card_image_of_injective _ hi]; simp; ring
  obtain ⟨A', hA', hA'c⟩ := exists_subset_card_eq (hsize.trans_eq hAc.symm)
  have hR m : sumRep (A' : Set ℕ) m ≤ k := by
    have hmon : sumRep (A' : Set ℕ) m ≤ sumRep (A : Set ℕ) m := by
      rw [sumRep_def, sumRep_def]; exact card_le_card fun p hp => by simp only [mem_filter, mem_coe] at hp ⊢; exact ⟨hp.1, hA' hp.2.1, hA' hp.2.2⟩
    refine hmon.trans ((?_ : sumRep (A : Set ℕ) m ≤ 4).trans hk)
    rw [sumRep_def]; simp only [mem_coe]
    set R := {p ∈ HasAntidiagonal.antidiagonal m | p.1 ∈ A ∧ p.2 ∈ A}
    rcases R.eq_empty_or_nonempty with hR | ⟨w, hw⟩
    · simp [hR]
    · simp only [R, mem_filter, HasAntidiagonal.mem_antidiagonal] at hw; obtain ⟨hwm, hw1, hw2⟩ := hw
      obtain ⟨u, _, hu⟩ := mem_image.1 hw1; obtain ⟨v, _, hv⟩ := mem_image.1 hw2
      let rs : Finset (Fin a) := {u.1, v.1}; let cs : Finset (Fin (a ^ 2)) := {u.2, v.2}
      refine (card_le_card_of_injOn Prod.fst (t := (rs ×ˢ cs).image enc) (fun z (hz : z ∈ R) => by
        simp only [R, mem_filter, HasAntidiagonal.mem_antidiagonal] at hz
        obtain ⟨p, _, hp⟩ := mem_image.1 hz.2.1; obtain ⟨q, _, hq⟩ := mem_image.1 hz.2.2
        obtain ⟨hr1, hc1⟩ := hr (p := p) (q := q) (u := u) (v := v) (by rw [hp, hq, hu, hv, hwm, hz.1])
        exact mem_image.2 ⟨p, mem_product.2 ⟨by simpa [rs] using hr1.imp And.left And.left, by simpa [cs] using hc1.imp And.left And.left⟩, hp⟩)
        fun x hx y hy hxy => by simp only [R, mem_coe, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx hy; exact Prod.ext hxy (by omega)).trans
        (card_image_le.trans ?_)
      rw [card_product]
      exact Nat.mul_le_mul (by simpa [rs] using card_insert_le u.1 ({v.1} : Finset (Fin a))) (by simpa [cs] using card_insert_le u.2 ({v.2} : Finset (Fin (a ^ 2))))
  have hH : Erdos772.H k n ≤ 2 * a ^ 2 := csSup_le' fun r ⟨_, hrr⟩ => by
    obtain ⟨S, hS, hsid, hle⟩ := hrr A' hA'c hR; have hSA : S ⊆ A := hS.trans hA'
    let T := univ.filter fun p : Fin a × Fin (a ^ 2) => enc p ∈ S
    have hST : T.image enc = S := by
      ext m; simp only [T, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun hm => by obtain ⟨p, _, h⟩ := mem_image.1 (hSA hm); exact ⟨p, h.symm ▸ hm, h⟩⟩
    let pk (j : Fin (a ^ 2)) : Fin a := if h : ∃ i, (i, j) ∈ T then h.choose else ⟨0, ha0⟩
    have hpk {p : Fin a × Fin (a ^ 2)} (hp : p ∈ T) : (pk p.2, p.2) ∈ T := by have h : ∃ i, (i, p.2) ∈ T := ⟨p.1, hp⟩; simpa [pk, dif_pos h] using h.choose_spec
    let f (p : Fin a × Fin (a ^ 2)) : Fin (a ^ 2) ⊕ (Fin a × Fin a) := if p.1 = pk p.2 then .inl p.2 else .inr (pk p.2, p.1)
    have hf : Set.InjOn f (T : Set _) := fun p hp q hq he => by
      replace hp : p ∈ T := hp; replace hq : q ∈ T := hq
      by_cases hpr : p.1 = pk p.2 <;> by_cases hqr : q.1 = pk q.2
      · have hc := Sum.inl.inj (by simpa only [f, if_pos hpr, if_pos hqr] using he)
        exact Prod.ext (hpr.trans ((congrArg pk hc).trans hqr.symm)) hc
      · simp [f, hpr, hqr] at he
      · simp [f, hpr, hqr] at he
      · obtain ⟨hr1, hr2⟩ := Prod.mk.inj (Sum.inr.inj (by simpa only [f, if_neg hpr, if_neg hqr] using he))
        rcases hsid (enc p) (mem_filter.1 hp).2 (enc q) (mem_filter.1 hq).2 (enc (pk q.2, q.2)) (mem_filter.1 (hpk hq)).2
          (enc (pk p.2, p.2)) (mem_filter.1 (hpk hp)).2 (by dsimp [enc]; rw [hr1, hr2]; ring) with h | h
        · exact hi h.1
        · exact absurd (congrArg Prod.fst (hi h.1)) hpr
    refine hle.trans (by rw [← hST, card_image_of_injective _ hi]; simpa [two_mul, pow_two] using
      card_le_card_of_injOn (t := (univ : Finset (Fin (a ^ 2) ⊕ (Fin a × Fin a)))) f (fun _ _ => mem_univ _) hf)
  calc (Erdos772.H k n : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by exact_mod_cast hH
    _ ≤ 2 * (2 * x) ^ 2 := by gcongr
    _ = 8 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← hsqx]; ring
