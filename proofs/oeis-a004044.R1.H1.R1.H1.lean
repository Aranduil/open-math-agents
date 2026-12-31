import OMAReductions.R_oeis_a004044_R1_H1_R1

namespace KampsVanLint5

open OMA.S_oeis_a004044

private def cov2 : ℕ → ℕ
  | 0 => 0
  | 1 => 5
  | 2 => 8
  | _ => 9

private def cov3 : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | 2 => 14
  | 3 => 21
  | 4 => 23
  | _ => 27

private def ok3 (m r c : ℕ) : Bool :=
  decide (27 + 2 * m ≤ cov3 m + r + c)

private def ok2 (t sab sac sbc : ℕ) : Bool :=
  decide (9 + 3 * t ≤ cov2 t + sab + sac + sbc)

-- Part 1: Exact ball-union bounds in Fin 2 -> Fin 3 and Fin 3 -> Fin 3

private theorem ball2_card (c : Fin 2 → Fin 3) :
    (Finset.univ.filter (fun x : Fin 2 → Fin 3 => hammingDist x c ≤ 1)).card ≤ 5 := by
  let near : Finset (Fin 2 → Fin 3) :=
    Finset.univ.biUnion (fun i : Fin 2 => (Finset.univ.erase (c i)).image (Function.update c i))
  have hsub : Finset.univ.filter (fun x : Fin 2 → Fin 3 => hammingDist x c ≤ 1) ⊆ insert c near := by
    intro x hx
    have hd : hammingDist x c ≤ 1 := (Finset.mem_filter.mp hx).2
    by_cases hxc : x = c
    · exact Finset.mem_insert.mpr (Or.inl hxc)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxc
      have hone := Finset.card_le_one.mp hd
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, ?_⟩⟩)
      funext j
      by_cases hji : j = i
      · simp [hji]
      · rw [Function.update_of_ne hji]
        by_contra hne
        exact hji (hone j (by simp [Ne.symm hne]) i (by simp [hi]))
  have hnear : near.card ≤ 4 := by
    calc near.card
        ≤ ∑ i : Fin 2, ((Finset.univ.erase (c i)).image (Function.update c i)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 2, (Finset.univ.erase (c i)).card :=
            Finset.sum_le_sum fun i _ => Finset.card_image_le
      _ = 4 := by simp [Finset.card_erase_of_mem]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private theorem exists_far_pair2 :
    ∀ a0 a1 b0 b1 : Fin 3, (a0 ≠ b0 ∨ a1 ≠ b1) →
      ∃ u v : Fin 3, u ≠ a0 ∧ v ≠ a1 ∧ u ≠ b0 ∧ v ≠ b1 := by
  decide

private theorem ball2_pair (a b : Fin 2 → Fin 3) (hab : a ≠ b) :
    (Finset.univ.filter (fun x : Fin 2 → Fin 3 =>
      hammingDist x a ≤ 1 ∨ hammingDist x b ≤ 1)).card ≤ 8 := by
  have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
    by_contra h
    push Not at h
    apply hab
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  obtain ⟨u, v, hua, hva, hub, hvb⟩ := exists_far_pair2 (a 0) (a 1) (b 0) (b 1) hne
  let z : Fin 2 → Fin 3 := fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => v
  have hza : hammingDist z a = 2 := by
    change (Finset.univ.filter (fun i : Fin 2 => z i ≠ a i)).card = 2
    have heq : Finset.univ.filter (fun i : Fin 2 => z i ≠ a i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [z, hua, hva]
    rw [heq]
    decide
  have hzb : hammingDist z b = 2 := by
    change (Finset.univ.filter (fun i : Fin 2 => z i ≠ b i)).card = 2
    have heq : Finset.univ.filter (fun i : Fin 2 => z i ≠ b i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [z, hub, hvb]
    rw [heq]
    decide
  have hz_not : z ∉ Finset.univ.filter (fun x : Fin 2 → Fin 3 =>
      hammingDist x a ≤ 1 ∨ hammingDist x b ≤ 1) := by
    simp [hza, hzb]
  have hsub : Finset.univ.filter (fun x : Fin 2 → Fin 3 =>
      hammingDist x a ≤ 1 ∨ hammingDist x b ≤ 1) ⊆ Finset.univ.erase z := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ hx), Finset.mem_univ _⟩
  calc _ ≤ (Finset.univ.erase z : Finset (Fin 2 → Fin 3)).card := Finset.card_le_card hsub
    _ = 8 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        norm_num

private theorem union2_card_le (S : Finset (Fin 2 → Fin 3)) :
    (Finset.univ.filter (fun x : Fin 2 → Fin 3 => ∃ c ∈ S, hammingDist x c ≤ 1)).card ≤
      cov2 S.card := by
  rcases h : S.card with _ | _ | _ | n
  · have hS : S = ∅ := Finset.card_eq_zero.mp h
    subst hS
    simp [cov2]
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h
    simpa [cov2] using ball2_card c
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    simpa [cov2] using ball2_pair a b hab
  · calc (Finset.univ.filter (fun x : Fin 2 → Fin 3 => ∃ c ∈ S, hammingDist x c ≤ 1)).card
        ≤ (Finset.univ : Finset (Fin 2 → Fin 3)).card := Finset.card_filter_le _ _
      _ = 9 := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          norm_num
      _ = cov2 (n + 3) := rfl

private theorem ball3_card (c : Fin 3 → Fin 3) :
    (Finset.univ.filter (fun x : Fin 3 → Fin 3 => hammingDist x c ≤ 1)).card ≤ 7 := by
  let near : Finset (Fin 3 → Fin 3) :=
    Finset.univ.biUnion (fun i : Fin 3 => (Finset.univ.erase (c i)).image (Function.update c i))
  have hsub : Finset.univ.filter (fun x : Fin 3 → Fin 3 => hammingDist x c ≤ 1) ⊆ insert c near := by
    intro x hx
    have hd : hammingDist x c ≤ 1 := (Finset.mem_filter.mp hx).2
    by_cases hxc : x = c
    · exact Finset.mem_insert.mpr (Or.inl hxc)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxc
      have hone := Finset.card_le_one.mp hd
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, ?_⟩⟩)
      funext j
      by_cases hji : j = i
      · simp [hji]
      · rw [Function.update_of_ne hji]
        by_contra hne
        exact hji (hone j (by simp [Ne.symm hne]) i (by simp [hi]))
  have hnear : near.card ≤ 6 := by
    calc near.card
        ≤ ∑ i : Fin 3, ((Finset.univ.erase (c i)).image (Function.update c i)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 3, (Finset.univ.erase (c i)).card :=
            Finset.sum_le_sum fun i _ => Finset.card_image_le
      _ = 6 := by simp [Finset.card_erase_of_mem]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private def enc3 (v : Fin 3 → Fin 3) : Fin 27 :=
  ⟨(v 0).val * 9 + (v 1).val * 3 + (v 2).val, by
    have h0 := (v 0).isLt
    have h1 := (v 1).isLt
    have h2 := (v 2).isLt
    omega⟩

private def dec3 (k : Fin 27) : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨k.val / 9, by omega⟩
  | ⟨1, _⟩ => ⟨(k.val / 3) % 3, by omega⟩
  | ⟨2, _⟩ => ⟨k.val % 3, by omega⟩

private theorem dec3_enc3 (v : Fin 3 → Fin 3) : dec3 (enc3 v) = v := by
  funext i
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  fin_cases i <;> apply Fin.ext <;> dsimp [dec3, enc3] <;> omega

private theorem enc3_dec3 (k : Fin 27) : enc3 (dec3 k) = k := by
  apply Fin.ext
  have hk := k.isLt
  dsimp [enc3, dec3]
  omega

private def d3 (a b : ℕ) : ℕ :=
  (if a / 9 = b / 9 then 0 else 1) +
  (if (a / 3) % 3 = (b / 3) % 3 then 0 else 1) +
  (if a % 3 = b % 3 then 0 else 1)

private def mask3 : ℕ → ℕ
  | 0 => 262735
  | 1 => 525463
  | 2 => 1050919
  | 3 => 2101369
  | 4 => 4202682
  | 5 => 8405308
  | 6 => 16810441
  | 7 => 33620434
  | 8 => 67240420
  | 9 => 302593
  | 10 => 601602
  | 11 => 1199620
  | 12 => 2159112
  | 13 => 4289552
  | 14 => 8550432
  | 15 => 17011264
  | 16 => 33793152
  | 17 => 67356928
  | 18 => 20709889
  | 19 => 39584770
  | 20 => 77334532
  | 21 => 31723528
  | 22 => 48766992
  | 23 => 82853920
  | 24 => 119832640
  | 25 => 122224768
  | 26 => 127009024
  | _ => 0

private def pop27 (m : ℕ) : ℕ :=
  ((List.range 27).filter (fun i => m.testBit i)).length

private theorem hammingDist_dec3 (x k : Fin 27) :
    hammingDist (dec3 x) (dec3 k) = d3 x.val k.val := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_three]
  dsimp only [d3, dec3]
  simp only [ne_eq, Fin.mk.injEq]
  split_ifs <;> omega

private theorem mask3_bit_d3 :
    ∀ x k : Fin 27, (mask3 k.val).testBit x.val = decide (d3 x.val k.val ≤ 1) := by
  decide +kernel

private theorem mask3_bit (x k : Fin 27) :
    (mask3 k.val).testBit x.val = decide (hammingDist (dec3 x) (dec3 k) ≤ 1) := by
  rw [hammingDist_dec3]
  exact mask3_bit_d3 x k

private theorem mask3_four_sorted :
    (List.range 27).all (fun b =>
      (List.range (27 - b)).all (fun dc =>
        let c := b + dc
        (List.range (27 - c)).all (fun dd =>
          let d := c + dd
          decide (pop27 (mask3 0 ||| mask3 b ||| mask3 c ||| mask3 d) ≤ 23)))) = true := by
  decide +kernel

private theorem mask3_four_sorted_sound {b c d : ℕ}
    (hb : b < 27) (hc : c < 27) (hd : d < 27) (hbc : b ≤ c) (hcd : c ≤ d) :
    pop27 (mask3 0 ||| mask3 b ||| mask3 c ||| mask3 d) ≤ 23 := by
  have h1 := List.all_eq_true.mp mask3_four_sorted b (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 (c - b) (List.mem_range.mpr (by omega))
  have hcb : b + (c - b) = c := by omega
  try dsimp only at h2
  rw [hcb] at h2
  have h3 := List.all_eq_true.mp h2 (d - c) (List.mem_range.mpr (by omega))
  have hdc : c + (d - c) = d := by omega
  try dsimp only at h3
  rw [hdc] at h3
  exact of_decide_eq_true h3

private theorem or4_swap23 (x a b c : ℕ) :
    x ||| a ||| b ||| c = x ||| b ||| a ||| c := by
  rw [Nat.or_assoc x a b, Nat.or_comm a b, ← Nat.or_assoc x b a]

private theorem or4_swap34 (x a b c : ℕ) :
    x ||| a ||| b ||| c = x ||| a ||| c ||| b := by
  rw [Nat.or_assoc (x ||| a) b c, Nat.or_comm b c, ← Nat.or_assoc (x ||| a) c b]

private theorem mask3_four_all (b c d : Fin 27) :
    pop27 (mask3 0 ||| mask3 b.val ||| mask3 c.val ||| mask3 d.val) ≤ 23 := by
  rcases le_total b.val c.val with hbc | hcb
  · rcases le_total c.val d.val with hcd | hdc
    · exact mask3_four_sorted_sound b.isLt c.isLt d.isLt hbc hcd
    · rcases le_total b.val d.val with hbd | hdb
      · rw [or4_swap34]
        exact mask3_four_sorted_sound b.isLt d.isLt c.isLt hbd hdc
      · rw [or4_swap34, or4_swap23]
        exact mask3_four_sorted_sound d.isLt b.isLt c.isLt hdb hbc
  · rcases le_total b.val d.val with hbd | hdb
    · rw [or4_swap23]
      exact mask3_four_sorted_sound c.isLt b.isLt d.isLt hcb hbd
    · rcases le_total c.val d.val with hcd | hdc
      · rw [or4_swap23, or4_swap34]
        exact mask3_four_sorted_sound c.isLt d.isLt b.isLt hcd hdb
      · rw [or4_swap23, or4_swap34, or4_swap23]
        exact mask3_four_sorted_sound d.isLt c.isLt b.isLt hdc hcb

private theorem pop27_eq_card (m : ℕ) :
    (Finset.univ.filter (fun x : Fin 27 => m.testBit x.val = true)).card = pop27 m := by
  have h1 : (Finset.univ.filter (fun x : Fin 27 => m.testBit x.val = true)).card =
      ((Finset.range 27).filter (fun i => m.testBit i = true)).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and] at hx ⊢
      exact ⟨x.isLt, hx⟩
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩
  rw [h1]
  unfold pop27
  have hnd : ((List.range 27).filter (fun i => m.testBit i)).Nodup :=
    (List.nodup_range (n := 27)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [List.mem_toFinset, List.mem_filter, List.mem_range]

private theorem ball3_four_zero (b c d : Fin 3 → Fin 3) :
    (Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
      hammingDist x (fun _ => 0) ≤ 1 ∨ hammingDist x b ≤ 1 ∨
      hammingDist x c ≤ 1 ∨ hammingDist x d ≤ 1)).card ≤ 23 := by
  let m := mask3 0 ||| mask3 (enc3 b).val ||| mask3 (enc3 c).val ||| mask3 (enc3 d).val
  have h0 : dec3 ⟨0, by decide⟩ = (fun _ : Fin 3 => (0 : Fin 3)) := by decide
  have hcard : (Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
      hammingDist x (fun _ => 0) ≤ 1 ∨ hammingDist x b ≤ 1 ∨
      hammingDist x c ≤ 1 ∨ hammingDist x d ≤ 1)).card =
      (Finset.univ.filter (fun k : Fin 27 => m.testBit k.val = true)).card := by
    refine Finset.card_bij (fun x _ => enc3 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp only [m, Nat.testBit_or, Bool.or_eq_true]
      have hbit0 := mask3_bit (enc3 x) ⟨0, by decide⟩
      have hbitb := mask3_bit (enc3 x) (enc3 b)
      have hbitc := mask3_bit (enc3 x) (enc3 c)
      have hbitd := mask3_bit (enc3 x) (enc3 d)
      rw [dec3_enc3, h0] at hbit0
      rw [dec3_enc3, dec3_enc3] at hbitb hbitc hbitd
      rw [hbit0, hbitb, hbitc, hbitd]
      rcases hx with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (decide_eq_true h)))
      · exact Or.inl (Or.inl (Or.inr (decide_eq_true h)))
      · exact Or.inl (Or.inr (decide_eq_true h))
      · exact Or.inr (decide_eq_true h)
    · intro x₁ _ x₂ _ h
      have := congrArg dec3 h
      rwa [dec3_enc3, dec3_enc3] at this
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨dec3 k, ?_, enc3_dec3 k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [m, Nat.testBit_or, Bool.or_eq_true] at hk
      have hbit0 := mask3_bit k ⟨0, by decide⟩
      have hbitb := mask3_bit k (enc3 b)
      have hbitc := mask3_bit k (enc3 c)
      have hbitd := mask3_bit k (enc3 d)
      rw [h0] at hbit0
      rw [dec3_enc3] at hbitb hbitc hbitd
      rw [hbit0, hbitb, hbitc, hbitd] at hk
      rcases hk with ((h | h) | h) | h
      · exact Or.inl (of_decide_eq_true h)
      · exact Or.inr (Or.inl (of_decide_eq_true h))
      · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h)))
      · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h)))
  rw [hcard, pop27_eq_card]
  exact mask3_four_all (enc3 b) (enc3 c) (enc3 d)

private theorem sub_fin3_eq_iff : ∀ u v w : Fin 3, u - w = v - w ↔ u = v := by
  decide

private theorem hammingDist_sub3 (x y a : Fin 3 → Fin 3) :
    hammingDist (fun i => x i - a i) (fun i => y i - a i) = hammingDist x y := by
  simp only [hammingDist]
  congr 1
  ext i
  simp [sub_fin3_eq_iff]

private theorem ball3_four (a b c d : Fin 3 → Fin 3) :
    (Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
      hammingDist x a ≤ 1 ∨ hammingDist x b ≤ 1 ∨
      hammingDist x c ≤ 1 ∨ hammingDist x d ≤ 1)).card ≤ 23 := by
  have hsub_self : (fun i : Fin 3 => a i - a i) = fun _ => 0 := by
    funext i
    exact sub_self (a i)
  have hcard : (Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
      hammingDist x a ≤ 1 ∨ hammingDist x b ≤ 1 ∨
      hammingDist x c ≤ 1 ∨ hammingDist x d ≤ 1)).card =
      (Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
        hammingDist x (fun _ => 0) ≤ 1 ∨
        hammingDist x (fun i => b i - a i) ≤ 1 ∨
        hammingDist x (fun i => c i - a i) ≤ 1 ∨
        hammingDist x (fun i => d i - a i) ≤ 1)).card := by
    refine Finset.card_bij (fun x _ i => x i - a i) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hsub_self]
      simpa only [hammingDist_sub3] using hx
    · intro x₁ _ x₂ _ h
      funext i
      exact (sub_fin3_eq_iff (x₁ i) (x₂ i) (a i)).mp (congrFun h i)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨fun i => y i + a i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd_sub : (fun i => (y i + a i) - a i) = y := by
          funext i
          exact add_sub_cancel_right (y i) (a i)
        rw [← hammingDist_sub3 _ a a, ← hammingDist_sub3 _ b a,
            ← hammingDist_sub3 _ c a, ← hammingDist_sub3 _ d a, hadd_sub, hsub_self]
        exact hy
      · funext i
        exact add_sub_cancel_right (y i) (a i)
  rw [hcard]
  exact ball3_four_zero _ _ _

private theorem union3_card_le (S : Finset (Fin 3 → Fin 3)) :
    (Finset.univ.filter (fun x : Fin 3 → Fin 3 => ∃ c ∈ S, hammingDist x c ≤ 1)).card ≤
      cov3 S.card := by
  by_cases hle3 : S.card ≤ 3
  · have hsub : Finset.univ.filter (fun x : Fin 3 → Fin 3 => ∃ c ∈ S, hammingDist x c ≤ 1) ⊆
        S.biUnion (fun c => Finset.univ.filter (fun x => hammingDist x c ≤ 1)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨c, hc, hd⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ c ∈ S, (Finset.univ.filter (fun x : Fin 3 → Fin 3 => hammingDist x c ≤ 1)).card ≤
        S.card * 7 := by
      calc _ ≤ ∑ _c ∈ S, 7 := Finset.sum_le_sum fun c _ => ball3_card c
        _ = S.card * 7 := by simp
    have h3 : S.card * 7 = cov3 S.card := by
      interval_cases S.card <;> rfl
    omega
  · by_cases h4 : S.card = 4
    · rw [h4]
      obtain ⟨a, S1, _, rfl, h1⟩ := Finset.card_eq_succ.mp h4
      obtain ⟨b, S2, _, rfl, h2⟩ := Finset.card_eq_succ.mp h1
      obtain ⟨c, S3, _, rfl, h3⟩ := Finset.card_eq_succ.mp h2
      obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp h3
      have hsub : Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
          ∃ e ∈ insert a (insert b (insert c ({d} : Finset (Fin 3 → Fin 3)))), hammingDist x e ≤ 1) ⊆
          Finset.univ.filter (fun x : Fin 3 → Fin 3 =>
            hammingDist x a ≤ 1 ∨ hammingDist x b ≤ 1 ∨
            hammingDist x c ≤ 1 ∨ hammingDist x d ≤ 1) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with ⟨e, rfl | rfl | rfl | rfl, hd⟩
        · exact Or.inl hd
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (Or.inl hd))
        · exact Or.inr (Or.inr (Or.inr hd))
      exact (Finset.card_le_card hsub).trans (ball3_four a b c d)
    · have h5 : 5 ≤ S.card := by omega
      have hcov : cov3 S.card = 27 := by
        rcases hn : S.card with _ | _ | _ | _ | _ | n <;> first | omega | rfl
      rw [hcov]
      calc (Finset.univ.filter (fun x : Fin 3 → Fin 3 => ∃ c ∈ S, hammingDist x c ≤ 1)).card
          ≤ (Finset.univ : Finset (Fin 3 → Fin 3)).card := Finset.card_filter_le _ _
        _ = 27 := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            norm_num

-- Part 2: Slice counts and covering inequalities in Fin 5 -> Fin 3

private def H (C : Finset (Fin 5 → Fin 3)) (i : Fin 5) (a : Fin 3) : ℕ :=
  (C.filter (fun c => c i = a)).card

private def S2 (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (a b : Fin 3) : ℕ :=
  (C.filter (fun c => c i = a ∧ c j = b)).card

private def T3 (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (a b d : Fin 3) : ℕ :=
  (C.filter (fun c => c i = a ∧ c j = b ∧ c k = d)).card

private theorem sum_H (C : Finset (Fin 5 → Fin 3)) (i : Fin 5) :
    H C i 0 + H C i 1 + H C i 2 = C.card := by
  have hpart : (∑ a : Fin 3, (C.filter (fun c => c i = a)).card) = C.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact hab (hc1.2.symm.trans hc2.2)
  rw [Fin.sum_univ_three] at hpart
  exact hpart

private theorem sum_S2_right (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (a : Fin 3) :
    S2 C i j a 0 + S2 C i j a 1 + S2 C i j a 2 = H C i a := by
  have hpart : (∑ b : Fin 3, (C.filter (fun c => c i = a ∧ c j = b)).card) = H C i a := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp
    · intro b₁ _ b₂ _ hb
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact hb (hc1.2.2.symm.trans hc2.2.2)
  rw [Fin.sum_univ_three] at hpart
  exact hpart

private theorem sum_S2_left (C : Finset (Fin 5 → Fin 3)) (i j : Fin 5) (b : Fin 3) :
    S2 C i j 0 b + S2 C i j 1 b + S2 C i j 2 b = H C j b := by
  have hpart : (∑ a : Fin 3, (C.filter (fun c => c i = a ∧ c j = b)).card) = H C j b := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hc, _, hj⟩ => ⟨hc, hj⟩, fun ⟨hc, hj⟩ => ⟨c i, hc, rfl, hj⟩⟩
    · intro a₁ _ a₂ _ ha
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact ha (hc1.2.1.symm.trans hc2.2.1)
  rw [Fin.sum_univ_three] at hpart
  exact hpart

private theorem sum_T3_third (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (a b : Fin 3) :
    T3 C i j k a b 0 + T3 C i j k a b 1 + T3 C i j k a b 2 = S2 C i j a b := by
  have hpart : (∑ d : Fin 3, (C.filter (fun c => c i = a ∧ c j = b ∧ c k = d)).card) =
      S2 C i j a b := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp
    · intro d₁ _ d₂ _ hd
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact hd (hc1.2.2.2.symm.trans hc2.2.2.2)
  rw [Fin.sum_univ_three] at hpart
  exact hpart

private theorem sum_T3_second (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (a d : Fin 3) :
    T3 C i j k a 0 d + T3 C i j k a 1 d + T3 C i j k a 2 d = S2 C i k a d := by
  have hpart : (∑ b : Fin 3, (C.filter (fun c => c i = a ∧ c j = b ∧ c k = d)).card) =
      S2 C i k a d := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hc, hi, _, hk⟩ => ⟨hc, hi, hk⟩, fun ⟨hc, hi, hk⟩ => ⟨c j, hc, hi, rfl, hk⟩⟩
    · intro b₁ _ b₂ _ hb
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact hb (hc1.2.2.1.symm.trans hc2.2.2.1)
  rw [Fin.sum_univ_three] at hpart
  exact hpart

private theorem sum_T3_first (C : Finset (Fin 5 → Fin 3)) (i j k : Fin 5) (b d : Fin 3) :
    T3 C i j k 0 b d + T3 C i j k 1 b d + T3 C i j k 2 b d = S2 C j k b d := by
  have hpart : (∑ a : Fin 3, (C.filter (fun c => c i = a ∧ c j = b ∧ c k = d)).card) =
      S2 C j k b d := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp
    · intro a₁ _ a₂ _ ha
      simp only [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact ha (hc1.2.1.symm.trans hc2.2.1)
  rw [Fin.sum_univ_three] at hpart
  exact hpart

private theorem eq_update_of_hammingDist_le_one {x c : Fin 5 → Fin 3} {i : Fin 5}
    (hd : hammingDist x c ≤ 1) (hne : x i ≠ c i) :
    x = Function.update c i (x i) := by
  funext m
  by_cases hm : m = i
  · subst hm
    simp
  · rw [Function.update_of_ne hm]
    by_contra hne'
    have hsub : ({i, m} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun t => x t ≠ c t) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [hne, hne']
    have h2 : 2 ≤ hammingDist x c := by
      calc 2 = ({i, m} : Finset (Fin 5)).card := (Finset.card_pair (Ne.symm hm)).symm
        _ ≤ hammingDist x c := Finset.card_le_card hsub
    omega

private theorem hammingDist_ge_two_of_ne_pair {x c : Fin 5 → Fin 3} {i j : Fin 5}
    (hij : i ≠ j) (hi : x i ≠ c i) (hj : x j ≠ c j) :
    2 ≤ hammingDist x c := by
  have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun t => x t ≠ c t) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [hi, hj]
  calc 2 = ({i, j} : Finset (Fin 5)).card := (Finset.card_pair hij).symm
    _ ≤ hammingDist x c := Finset.card_le_card hsub

private theorem card_filter_eq_81 (i : Fin 5) (a : Fin 3) :
    (Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a)).card = 81 := by
  have hcard : (Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a)).card =
      (Finset.univ : Finset (Fin 4 → Fin 3)).card := by
    refine Finset.card_bij (fun x _ => i.removeNth x) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have h1 := Fin.insertNth_self_removeNth i x₁
      have h2 := Fin.insertNth_self_removeNth i x₂
      rw [← h1, ← h2, hx₁, hx₂, h]
    · intro y _
      refine ⟨i.insertNth a y, ?_, by simp⟩
      simp [Fin.insertNth_apply_same]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

private theorem ball_in_hyperplane_le_9 (i : Fin 5) (a : Fin 3) (c : Fin 5 → Fin 3) (hc : c i = a) :
    ((Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a)).filter
      (fun x => hammingDist x c ≤ 1)).card ≤ 9 := by
  let near : Finset (Fin 5 → Fin 3) :=
    (Finset.univ.erase i).biUnion (fun j => (Finset.univ.erase (c j)).image (Function.update c j))
  have hsub : (Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a)).filter
      (fun x => hammingDist x c ≤ 1) ⊆ insert c near := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hxc : x = c
    · exact Finset.mem_insert.mpr (Or.inl hxc)
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hxc
      have hji : j ≠ i := fun h => hj (by rw [h, hx.1, hc])
      have hupd := eq_update_of_hammingDist_le_one hx.2 hj
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr
        ⟨hji, Finset.mem_univ _⟩, Finset.mem_image.mpr ⟨x j, Finset.mem_erase.mpr
        ⟨hj, Finset.mem_univ _⟩, hupd.symm⟩⟩)
  have hnear : near.card ≤ 8 := by
    calc near.card
        ≤ ∑ j ∈ Finset.univ.erase i,
            ((Finset.univ.erase (c j)).image (Function.update c j)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (Finset.univ.erase (c j)).card :=
            Finset.sum_le_sum fun j _ => Finset.card_image_le
      _ = ∑ _j ∈ Finset.univ.erase i, 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp
      _ = 8 := by simp [Finset.card_erase_of_mem]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private theorem hyperplane_ge_seven (C : Finset (Fin 5 → Fin 3)) (hc : IsCoveringCode 5 C)
    (hC : C.card ≤ 26) (i : Fin 5) (a : Fin 3) :
    7 ≤ H C i a := by
  let U := Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a)
  let Cin := C.filter (fun c => c i = a)
  let Cout := C.filter (fun c => c i ≠ a)
  have hsub : U ⊆
      (Cin.biUnion (fun c => U.filter (fun x => hammingDist x c ≤ 1))) ∪
      (Cout.image (fun c => Function.update c i a)) := by
    intro x hx
    have hxi : x i = a := (Finset.mem_filter.mp hx).2
    obtain ⟨c, hcC, hd⟩ := hc x
    by_cases hci : c i = a
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hcC, hci⟩, Finset.mem_filter.mpr ⟨hx, hd⟩⟩)
    · have hupd := eq_update_of_hammingDist_le_one hd (by rw [hxi]; exact Ne.symm hci)
      rw [hxi] at hupd
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hcC, hci⟩, hupd.symm⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (Cin.biUnion (fun c => U.filter (fun x => hammingDist x c ≤ 1))).card ≤
      9 * Cin.card := by
    calc _ ≤ ∑ c ∈ Cin, (U.filter (fun x => hammingDist x c ≤ 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Cin, 9 := Finset.sum_le_sum fun c hc' =>
            ball_in_hyperplane_le_9 i a c (Finset.mem_filter.mp hc').2
      _ = 9 * Cin.card := by simp [mul_comm]
  have h3 : (Cout.image (fun c => Function.update c i a)).card ≤ Cout.card := Finset.card_image_le
  have hsplit : Cin.card + Cout.card = C.card := Finset.card_filter_add_card_filter_not _
  have hU : U.card = 81 := card_filter_eq_81 i a
  change 7 ≤ Cin.card
  omega

private theorem slice2_bound (C : Finset (Fin 5 → Fin 3)) (hc : IsCoveringCode 5 C)
    {i j : Fin 5} (hij : i ≠ j) (a b : Fin 3) :
    27 + 2 * S2 C i j a b ≤ cov3 (S2 C i j a b) + H C i a + H C j b := by
  have hcard_rem : Fintype.card {m : Fin 5 // m ≠ i ∧ m ≠ j} = 3 := by
    have hset : (Finset.univ.filter (fun m : Fin 5 => m ≠ i ∧ m ≠ j)) =
        (Finset.univ.erase i).erase j := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      tauto
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  let e : {m : Fin 5 // m ≠ i ∧ m ≠ j} ≃ Fin 3 := Fintype.equivFinOfCardEq hcard_rem
  let proj (x : Fin 5 → Fin 3) : Fin 3 → Fin 3 := fun t => x (e.symm t).val
  let lift (u : Fin 3 → Fin 3) : Fin 5 → Fin 3 := fun m =>
    if hm1 : m = i then a
    else if hm2 : m = j then b
    else u (e ⟨m, hm1, hm2⟩)
  let U := Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a ∧ x j = b)
  have hproj_lift : ∀ u, proj (lift u) = u := by
    intro u
    funext t
    dsimp only [proj, lift]
    have hprop := (e.symm t).property
    rw [dif_neg hprop.1, dif_neg hprop.2]
    have : (⟨(e.symm t).val, hprop.1, hprop.2⟩ : {m : Fin 5 // m ≠ i ∧ m ≠ j}) = e.symm t := rfl
    rw [this, e.apply_symm_apply]
  have hlift_proj : ∀ x ∈ U, lift (proj x) = x := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext m
    dsimp only [lift, proj]
    split_ifs with hm1 hm2
    · rw [hm1, hx.1]
    · rw [hm2, hx.2]
    · rw [e.symm_apply_apply]
  have hlift_mem : ∀ u, lift u ∈ U := by
    intro u
    simp [U, lift, hij.symm]
  have hdist_eq : ∀ x ∈ U, ∀ y ∈ U, hammingDist (proj x) (proj y) = hammingDist x y := by
    intro x hx y hy
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    simp only [hammingDist]
    refine Finset.card_bij (fun t _ => (e.symm t).val) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h
      exact e.symm.injective (Subtype.ext h)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hmi : m ≠ i := fun h => hm (by rw [h, hx.1, hy.1])
      have hmj : m ≠ j := fun h => hm (by rw [h, hx.2, hy.2])
      refine ⟨e ⟨m, hmi, hmj⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
      simpa using hm
  have hU_card : U.card = 27 := by
    have hbij : U.card = (Finset.univ : Finset (Fin 3 → Fin 3)).card := by
      refine Finset.card_bij (fun x _ => proj x) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        rw [← hlift_proj x₁ hx₁, ← hlift_proj x₂ hx₂, h]
      · intro u _
        exact ⟨lift u, hlift_mem u, hproj_lift u⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  let Cin := C.filter (fun c => c i = a ∧ c j = b)
  let Ci := C.filter (fun c => c i = a ∧ c j ≠ b)
  let Cj := C.filter (fun c => c i ≠ a ∧ c j = b)
  let Uin := U.filter (fun x => ∃ c ∈ Cin, hammingDist x c ≤ 1)
  have hsub : U ⊆ Uin ∪ (Ci.image (fun c => Function.update c j b)) ∪
      (Cj.image (fun c => Function.update c i a)) := by
    intro x hx
    have hxi : x i = a := (Finset.mem_filter.mp hx).2.1
    have hxj : x j = b := (Finset.mem_filter.mp hx).2.2
    obtain ⟨c, hcC, hd⟩ := hc x
    by_cases hci : c i = a <;> by_cases hcj : c j = b
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hx, c, Finset.mem_filter.mpr ⟨hcC, hci, hcj⟩, hd⟩))
    · have hupd := eq_update_of_hammingDist_le_one hd (by rw [hxj]; exact Ne.symm hcj)
      rw [hxj] at hupd
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hci, hcj⟩, hupd.symm⟩))
    · have hupd := eq_update_of_hammingDist_le_one hd (by rw [hxi]; exact Ne.symm hci)
      rw [hxi] at hupd
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hci, hcj⟩, hupd.symm⟩)
    · exfalso
      have := hammingDist_ge_two_of_ne_pair (x := x) (c := c) hij
        (by rw [hxi]; exact Ne.symm hci) (by rw [hxj]; exact Ne.symm hcj)
      omega
  have hUin_le : Uin.card ≤ cov3 Cin.card := by
    have hcard_img : (Cin.image proj).card = Cin.card := by
      rw [Finset.card_image_iff]
      intro c₁ hc₁ c₂ hc₂ h
      have hc₁U : c₁ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₁).2⟩
      have hc₂U : c₂ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₂).2⟩
      rw [← hlift_proj c₁ hc₁U, ← hlift_proj c₂ hc₂U, h]
    have hUin_eq : Uin.card =
        (Finset.univ.filter (fun u : Fin 3 → Fin 3 =>
          ∃ v ∈ Cin.image proj, hammingDist u v ≤ 1)).card := by
      refine Finset.card_bij (fun x _ => proj x) ?_ ?_ ?_
      · intro x hx
        simp only [Uin, Finset.mem_filter] at hx
        obtain ⟨hxU, c, hcIn, hd⟩ := hx
        have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcIn).2⟩
        rw [← hdist_eq x hxU c hcU] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, proj c, Finset.mem_image_of_mem _ hcIn, hd⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [← hlift_proj x₁ (Finset.mem_filter.mp hx₁).1,
            ← hlift_proj x₂ (Finset.mem_filter.mp hx₂).1, h]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu
        obtain ⟨_, ⟨c, hcIn, rfl⟩, hd⟩ := hu
        have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcIn).2⟩
        have hlu : lift u ∈ U := hlift_mem u
        rw [← hproj_lift u] at hd
        rw [hdist_eq (lift u) hlu c hcU] at hd
        exact ⟨lift u, Finset.mem_filter.mpr ⟨hlu, c, hcIn, hd⟩, hproj_lift u⟩
    rw [hUin_eq, ← hcard_img]
    exact union3_card_le (Cin.image proj)
  have hCi_card : Cin.card + Ci.card = H C i a := by
    have h1 : Cin = (C.filter (fun c => c i = a)).filter (fun c => c j = b) := by
      ext c; simp only [Cin, Finset.mem_filter]; tauto
    have h2 : Ci = (C.filter (fun c => c i = a)).filter (fun c => ¬ c j = b) := by
      ext c; simp only [Ci, Finset.mem_filter]; tauto
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  have hCj_card : Cin.card + Cj.card = H C j b := by
    have h1 : Cin = (C.filter (fun c => c j = b)).filter (fun c => c i = a) := by
      ext c; simp only [Cin, Finset.mem_filter]; tauto
    have h2 : Cj = (C.filter (fun c => c j = b)).filter (fun c => ¬ c i = a) := by
      ext c; simp only [Cj, Finset.mem_filter]; tauto
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 : (Ci.image (fun c => Function.update c j b)).card ≤ Ci.card := Finset.card_image_le
  have h3 : (Cj.image (fun c => Function.update c i a)).card ≤ Cj.card := Finset.card_image_le
  change 27 + 2 * Cin.card ≤ cov3 Cin.card + H C i a + H C j b
  omega

private theorem slice3_bound (C : Finset (Fin 5 → Fin 3)) (hc : IsCoveringCode 5 C)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : Fin 3) :
    9 + 3 * T3 C i j k a b d ≤
      cov2 (T3 C i j k a b d) + S2 C i j a b + S2 C i k a d + S2 C j k b d := by
  have hcard_rem : Fintype.card {m : Fin 5 // m ≠ i ∧ m ≠ j ∧ m ≠ k} = 2 := by
    have hset : (Finset.univ.filter (fun m : Fin 5 => m ≠ i ∧ m ≠ j ∧ m ≠ k)) =
        ((Finset.univ.erase i).erase j).erase k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      tauto
    rw [Fintype.card_subtype, hset,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  let e : {m : Fin 5 // m ≠ i ∧ m ≠ j ∧ m ≠ k} ≃ Fin 2 := Fintype.equivFinOfCardEq hcard_rem
  let proj (x : Fin 5 → Fin 3) : Fin 2 → Fin 3 := fun t => x (e.symm t).val
  let lift (u : Fin 2 → Fin 3) : Fin 5 → Fin 3 := fun m =>
    if hm1 : m = i then a
    else if hm2 : m = j then b
    else if hm3 : m = k then d
    else u (e ⟨m, hm1, hm2, hm3⟩)
  let U := Finset.univ.filter (fun x : Fin 5 → Fin 3 => x i = a ∧ x j = b ∧ x k = d)
  have hproj_lift : ∀ u, proj (lift u) = u := by
    intro u
    funext t
    dsimp only [proj, lift]
    have hprop := (e.symm t).property
    rw [dif_neg hprop.1, dif_neg hprop.2.1, dif_neg hprop.2.2]
    have : (⟨(e.symm t).val, hprop.1, hprop.2.1, hprop.2.2⟩ :
        {m : Fin 5 // m ≠ i ∧ m ≠ j ∧ m ≠ k}) = e.symm t := rfl
    rw [this, e.apply_symm_apply]
  have hlift_proj : ∀ x ∈ U, lift (proj x) = x := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext m
    dsimp only [lift, proj]
    split_ifs with hm1 hm2 hm3
    · rw [hm1, hx.1]
    · rw [hm2, hx.2.1]
    · rw [hm3, hx.2.2]
    · rw [e.symm_apply_apply]
  have hlift_mem : ∀ u, lift u ∈ U := by
    intro u
    simp [U, lift, hij.symm, hik.symm, hjk.symm]
  have hdist_eq : ∀ x ∈ U, ∀ y ∈ U, hammingDist (proj x) (proj y) = hammingDist x y := by
    intro x hx y hy
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    simp only [hammingDist]
    refine Finset.card_bij (fun t _ => (e.symm t).val) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h
      exact e.symm.injective (Subtype.ext h)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hmi : m ≠ i := fun h => hm (by rw [h, hx.1, hy.1])
      have hmj : m ≠ j := fun h => hm (by rw [h, hx.2.1, hy.2.1])
      have hmk : m ≠ k := fun h => hm (by rw [h, hx.2.2, hy.2.2])
      refine ⟨e ⟨m, hmi, hmj, hmk⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
      simpa using hm
  have hU_card : U.card = 9 := by
    have hbij : U.card = (Finset.univ : Finset (Fin 2 → Fin 3)).card := by
      refine Finset.card_bij (fun x _ => proj x) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        rw [← hlift_proj x₁ hx₁, ← hlift_proj x₂ hx₂, h]
      · intro u _
        exact ⟨lift u, hlift_mem u, hproj_lift u⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  let Cin := C.filter (fun c => c i = a ∧ c j = b ∧ c k = d)
  let Cij := C.filter (fun c => c i = a ∧ c j = b ∧ c k ≠ d)
  let Cik := C.filter (fun c => c i = a ∧ c j ≠ b ∧ c k = d)
  let Cjk := C.filter (fun c => c i ≠ a ∧ c j = b ∧ c k = d)
  let Uin := U.filter (fun x => ∃ c ∈ Cin, hammingDist x c ≤ 1)
  have hsub : U ⊆ Uin ∪ (Cij.image (fun c => Function.update c k d)) ∪
      (Cik.image (fun c => Function.update c j b)) ∪
      (Cjk.image (fun c => Function.update c i a)) := by
    intro x hx
    have hxi : x i = a := (Finset.mem_filter.mp hx).2.1
    have hxj : x j = b := (Finset.mem_filter.mp hx).2.2.1
    have hxk : x k = d := (Finset.mem_filter.mp hx).2.2.2
    obtain ⟨c, hcC, hd⟩ := hc x
    by_cases hci : c i = a <;> by_cases hcj : c j = b <;> by_cases hck : c k = d
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hx, c, Finset.mem_filter.mpr ⟨hcC, hci, hcj, hck⟩, hd⟩)))
    · have hupd := eq_update_of_hammingDist_le_one hd (by rw [hxk]; exact Ne.symm hck)
      rw [hxk] at hupd
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hci, hcj, hck⟩, hupd.symm⟩)))
    · have hupd := eq_update_of_hammingDist_le_one hd (by rw [hxj]; exact Ne.symm hcj)
      rw [hxj] at hupd
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hci, hcj, hck⟩, hupd.symm⟩))
    · exfalso
      have := hammingDist_ge_two_of_ne_pair (x := x) (c := c) hjk
        (by rw [hxj]; exact Ne.symm hcj) (by rw [hxk]; exact Ne.symm hck)
      omega
    · have hupd := eq_update_of_hammingDist_le_one hd (by rw [hxi]; exact Ne.symm hci)
      rw [hxi] at hupd
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hci, hcj, hck⟩, hupd.symm⟩)
    · exfalso
      have := hammingDist_ge_two_of_ne_pair (x := x) (c := c) hik
        (by rw [hxi]; exact Ne.symm hci) (by rw [hxk]; exact Ne.symm hck)
      omega
    · exfalso
      have := hammingDist_ge_two_of_ne_pair (x := x) (c := c) hij
        (by rw [hxi]; exact Ne.symm hci) (by rw [hxj]; exact Ne.symm hcj)
      omega
    · exfalso
      have := hammingDist_ge_two_of_ne_pair (x := x) (c := c) hij
        (by rw [hxi]; exact Ne.symm hci) (by rw [hxj]; exact Ne.symm hcj)
      omega
  have hUin_le : Uin.card ≤ cov2 Cin.card := by
    have hcard_img : (Cin.image proj).card = Cin.card := by
      rw [Finset.card_image_iff]
      intro c₁ hc₁ c₂ hc₂ h
      have hc₁U : c₁ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₁).2⟩
      have hc₂U : c₂ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₂).2⟩
      rw [← hlift_proj c₁ hc₁U, ← hlift_proj c₂ hc₂U, h]
    have hUin_eq : Uin.card =
        (Finset.univ.filter (fun u : Fin 2 → Fin 3 =>
          ∃ v ∈ Cin.image proj, hammingDist u v ≤ 1)).card := by
      refine Finset.card_bij (fun x _ => proj x) ?_ ?_ ?_
      · intro x hx
        simp only [Uin, Finset.mem_filter] at hx
        obtain ⟨hxU, c, hcIn, hd⟩ := hx
        have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcIn).2⟩
        rw [← hdist_eq x hxU c hcU] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, proj c, Finset.mem_image_of_mem _ hcIn, hd⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [← hlift_proj x₁ (Finset.mem_filter.mp hx₁).1,
            ← hlift_proj x₂ (Finset.mem_filter.mp hx₂).1, h]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu
        obtain ⟨_, ⟨c, hcIn, rfl⟩, hd⟩ := hu
        have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcIn).2⟩
        have hlu : lift u ∈ U := hlift_mem u
        rw [← hproj_lift u] at hd
        rw [hdist_eq (lift u) hlu c hcU] at hd
        exact ⟨lift u, Finset.mem_filter.mpr ⟨hlu, c, hcIn, hd⟩, hproj_lift u⟩
    rw [hUin_eq, ← hcard_img]
    exact union2_card_le (Cin.image proj)
  have hCij_card : Cin.card + Cij.card = S2 C i j a b := by
    have h1 : Cin = (C.filter (fun c => c i = a ∧ c j = b)).filter (fun c => c k = d) := by
      ext c; simp [Cin, and_assoc]
    have h2 : Cij = (C.filter (fun c => c i = a ∧ c j = b)).filter (fun c => ¬ c k = d) := by
      ext c; simp [Cij, and_assoc]
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  have hCik_card : Cin.card + Cik.card = S2 C i k a d := by
    have h1 : Cin = (C.filter (fun c => c i = a ∧ c k = d)).filter (fun c => c j = b) := by
      ext c; simp only [Cin, Finset.mem_filter]; tauto
    have h2 : Cik = (C.filter (fun c => c i = a ∧ c k = d)).filter (fun c => ¬ c j = b) := by
      ext c; simp only [Cik, Finset.mem_filter]; tauto
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  have hCjk_card : Cin.card + Cjk.card = S2 C j k b d := by
    have h1 : Cin = (C.filter (fun c => c j = b ∧ c k = d)).filter (fun c => c i = a) := by
      ext c; simp only [Cin, Finset.mem_filter]; tauto
    have h2 : Cjk = (C.filter (fun c => c j = b ∧ c k = d)).filter (fun c => ¬ c i = a) := by
      ext c; simp only [Cjk, Finset.mem_filter]; tauto
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have h2 : (Cij.image (fun c => Function.update c k d)).card ≤ Cij.card := Finset.card_image_le
  have h3 : (Cik.image (fun c => Function.update c j b)).card ≤ Cik.card := Finset.card_image_le
  have h4 : (Cjk.image (fun c => Function.update c i a)).card ≤ Cjk.card := Finset.card_image_le
  change 9 + 3 * Cin.card ≤ cov2 Cin.card + S2 C i j a b + S2 C i k a d + S2 C j k b d
  omega

-- Part 3: Finite 3x3 matrix and 3x3x3 tensor verification

private abbrev Mat3 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

private def matOfFn (f : Fin 3 → Fin 3 → ℕ) : Mat3 :=
  ((f 0 0, f 0 1, f 0 2), (f 1 0, f 1 1, f 1 2), (f 2 0, f 2 1, f 2 2))

private def matGet (M : Mat3) (i j : Fin 3) : ℕ :=
  let row := match i with | ⟨0, _⟩ => M.1 | ⟨1, _⟩ => M.2.1 | ⟨2, _⟩ => M.2.2
  match j with | ⟨0, _⟩ => row.1 | ⟨1, _⟩ => row.2.1 | ⟨2, _⟩ => row.2.2

private def rsum3 (M : Mat3) : ℕ × ℕ × ℕ :=
  (M.1.1 + M.1.2.1 + M.1.2.2, M.2.1.1 + M.2.1.2.1 + M.2.1.2.2, M.2.2.1 + M.2.2.2.1 + M.2.2.2.2)

private def csum3 (M : Mat3) : ℕ × ℕ × ℕ :=
  (M.1.1 + M.2.1.1 + M.2.2.1, M.1.2.1 + M.2.1.2.1 + M.2.2.2.1, M.1.2.2 + M.2.1.2.2 + M.2.2.2.2)

private def goodMats : List Mat3 := [
  ((3, 3, 2), (3, 3, 2), (2, 2, 5)),
  ((3, 3, 2), (3, 3, 2), (2, 2, 6)),
  ((3, 2, 3), (3, 2, 3), (2, 5, 3)),
  ((3, 2, 3), (3, 3, 2), (2, 4, 4)),
  ((3, 3, 2), (3, 2, 3), (2, 4, 4)),
  ((3, 3, 2), (3, 3, 2), (2, 3, 5)),
  ((3, 3, 2), (2, 2, 5), (3, 3, 3)),
  ((3, 3, 2), (2, 3, 4), (3, 2, 4)),
  ((3, 3, 2), (3, 2, 4), (2, 3, 4)),
  ((3, 3, 2), (3, 3, 3), (2, 2, 5)),
  ((3, 2, 3), (2, 3, 4), (3, 4, 2)),
  ((3, 2, 3), (2, 4, 3), (3, 3, 3)),
  ((3, 2, 3), (2, 5, 2), (3, 2, 4)),
  ((3, 2, 3), (3, 2, 4), (2, 5, 2)),
  ((3, 2, 3), (3, 3, 3), (2, 4, 3)),
  ((3, 2, 3), (3, 4, 2), (2, 3, 4)),
  ((3, 3, 2), (2, 2, 5), (3, 4, 2)),
  ((3, 3, 2), (2, 3, 4), (3, 3, 3)),
  ((3, 3, 2), (2, 4, 3), (3, 2, 4)),
  ((3, 3, 2), (3, 2, 4), (2, 4, 3)),
  ((3, 3, 2), (3, 3, 3), (2, 3, 4)),
  ((3, 3, 2), (3, 4, 2), (2, 2, 5)),
  ((4, 2, 2), (2, 2, 5), (2, 5, 2)),
  ((4, 2, 2), (2, 3, 4), (2, 4, 3)),
  ((4, 2, 2), (2, 4, 3), (2, 3, 4)),
  ((4, 2, 2), (2, 5, 2), (2, 2, 5))
]

private def allTriples : List (ℕ × ℕ × ℕ) :=
  (List.range 6).flatMap fun dr0 =>
    let r0 := 7 + dr0
    (List.range (13 - r0)).flatMap fun dr1 =>
      let r1 := r0 + dr1
      (List.range (13 - r1)).filterMap fun dr2 =>
        let r2 := r1 + dr2
        if r0 + r1 + r2 ≤ 26 then some (r0, r1, r2) else none

private def checkAllMats : Bool :=
  allTriples.all fun R =>
    let (r0, r1, r2) := R
    allTriples.all fun C =>
      let (c0, c1, c2) := C
      if r0 + r1 + r2 != c0 + c1 + c2 then true
      else
        (List.range (r0 + 1)).all fun m00 =>
          if !ok3 m00 r0 c0 then true
          else
            (List.range (r0 - m00 + 1)).all fun m01 =>
              let m02 := r0 - m00 - m01
              if !(ok3 m01 r0 c1 && ok3 m02 r0 c2) then true
              else
                (List.range (r1 + 1)).all fun m10 =>
                  if !(m00 + m10 ≤ c0 && ok3 m10 r1 c0) then true
                  else
                    (List.range (r1 - m10 + 1)).all fun m11 =>
                      let m12 := r1 - m10 - m11
                      if !(m01 + m11 ≤ c1 && m02 + m12 ≤ c2) then true
                      else
                        let m20 := c0 - m00 - m10
                        let m21 := c1 - m01 - m11
                        let m22 := c2 - m02 - m12
                        if !(ok3 m11 r1 c1 && ok3 m12 r1 c2 &&
                             ok3 m20 r2 c0 && ok3 m21 r2 c1 && ok3 m22 r2 c2) then true
                        else
                          decide (((m00, m01, m02), (m10, m11, m12), (m20, m21, m22)) ∈ goodMats)

private theorem checkAllMats_ok : checkAllMats = true := by
  decide +kernel

private theorem mem_allTriples {a b c : ℕ}
    (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c ≤ 26) :
    (a, b, c) ∈ allTriples := by
  unfold allTriples
  rw [List.mem_flatMap]
  refine ⟨a - 7, List.mem_range.mpr (by omega), ?_⟩
  have ha' : 7 + (a - 7) = a := by omega
  try dsimp only
  rw [ha', List.mem_flatMap]
  refine ⟨b - a, List.mem_range.mpr (by omega), ?_⟩
  have hb' : a + (b - a) = b := by omega
  try dsimp only
  rw [hb', List.mem_filterMap]
  refine ⟨c - b, List.mem_range.mpr (by omega), ?_⟩
  have hc' : b + (c - b) = c := by omega
  try dsimp only
  rw [hc', if_pos hsum]

private theorem mat_mem_goodMats (f : Fin 3 → Fin 3 → ℕ)
    (hr : ∀ a, 7 ≤ f a 0 + f a 1 + f a 2)
    (hc : ∀ b, 7 ≤ f 0 b + f 1 b + f 2 b)
    (hrs : f 0 0 + f 0 1 + f 0 2 ≤ f 1 0 + f 1 1 + f 1 2 ∧
           f 1 0 + f 1 1 + f 1 2 ≤ f 2 0 + f 2 1 + f 2 2)
    (hcs : f 0 0 + f 1 0 + f 2 0 ≤ f 0 1 + f 1 1 + f 2 1 ∧
           f 0 1 + f 1 1 + f 2 1 ≤ f 0 2 + f 1 2 + f 2 2)
    (htot : (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) ≤ 26)
    (hok : ∀ a b, 27 + 2 * f a b ≤ cov3 (f a b) + (f a 0 + f a 1 + f a 2) + (f 0 b + f 1 b + f 2 b)) :
    matOfFn f ∈ goodMats := by
  let r0 := f 0 0 + f 0 1 + f 0 2
  let r1 := f 1 0 + f 1 1 + f 1 2
  let r2 := f 2 0 + f 2 1 + f 2 2
  let c0 := f 0 0 + f 1 0 + f 2 0
  let c1 := f 0 1 + f 1 1 + f 2 1
  let c2 := f 0 2 + f 1 2 + f 2 2
  have hsum_eq : r0 + r1 + r2 = c0 + c1 + c2 := by dsimp [r0, r1, r2, c0, c1, c2]; omega
  have hR_mem : (r0, r1, r2) ∈ allTriples := mem_allTriples (hr 0) hrs.1 hrs.2 htot
  have hC_mem : (c0, c1, c2) ∈ allTriples := mem_allTriples (hc 0) hcs.1 hcs.2 (by omega)
  have h1 := List.all_eq_true.mp checkAllMats_ok (r0, r1, r2) hR_mem
  have h2 := List.all_eq_true.mp h1 (c0, c1, c2) hC_mem
  dsimp only at h2
  have hne_false : (r0 + r1 + r2 != c0 + c1 + c2) = false := by simp [hsum_eq]
  simp only [hne_false, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (f 0 0) (List.mem_range.mpr (by dsimp [r0]; omega))
  have hok00 : ok3 (f 0 0) r0 c0 = true := decide_eq_true (hok 0 0)
  simp only [hok00, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 (f 0 1) (List.mem_range.mpr (by dsimp [r0]; omega))
  have hm02 : r0 - f 0 0 - f 0 1 = f 0 2 := by dsimp [r0]; omega
  try dsimp only at h4
  rw [hm02] at h4
  have hok01 : ok3 (f 0 1) r0 c1 = true := decide_eq_true (hok 0 1)
  have hok02 : ok3 (f 0 2) r0 c2 = true := decide_eq_true (hok 0 2)
  simp only [hok01, hok02, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 (f 1 0) (List.mem_range.mpr (by dsimp [r1]; omega))
  have hle10 : f 0 0 + f 1 0 ≤ c0 := by dsimp [c0]; omega
  have hok10 : ok3 (f 1 0) r1 c0 = true := decide_eq_true (hok 1 0)
  simp only [decide_eq_true hle10, hok10, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5
  have h6 := List.all_eq_true.mp h5 (f 1 1) (List.mem_range.mpr (by dsimp [r1]; omega))
  have hm12 : r1 - f 1 0 - f 1 1 = f 1 2 := by dsimp [r1]; omega
  have hle11 : f 0 1 + f 1 1 ≤ c1 := by dsimp [c1]; omega
  have hle12 : f 0 2 + f 1 2 ≤ c2 := by dsimp [c2]; omega
  have hm20 : c0 - f 0 0 - f 1 0 = f 2 0 := by dsimp [c0]; omega
  have hm21 : c1 - f 0 1 - f 1 1 = f 2 1 := by dsimp [c1]; omega
  have hm22 : c2 - f 0 2 - f 1 2 = f 2 2 := by dsimp [c2]; omega
  try dsimp only at h6
  simp only [hm12, decide_eq_true hle11, decide_eq_true hle12, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
  rw [hm20, hm21, hm22] at h6
  have hok11 : ok3 (f 1 1) r1 c1 = true := decide_eq_true (hok 1 1)
  have hok12 : ok3 (f 1 2) r1 c2 = true := decide_eq_true (hok 1 2)
  have hok20 : ok3 (f 2 0) r2 c0 = true := decide_eq_true (hok 2 0)
  have hok21 : ok3 (f 2 1) r2 c1 = true := decide_eq_true (hok 2 1)
  have hok22 : ok3 (f 2 2) r2 c2 = true := decide_eq_true (hok 2 2)
  simp only [hok11, hok12, hok20, hok21, hok22, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
  exact of_decide_eq_true h6

private def tensorGoodProp (Sab : Mat3) (l0 l1 l2 : Mat3) : Bool :=
  let heavy := (List.finRange 3).flatMap fun a =>
    (List.finRange 3).filterMap fun b =>
      if 5 ≤ matGet Sab a b then some (a, b) else none
  match heavy with
  | [(a0, b0)] =>
    let lay := match a0 with | ⟨0, _⟩ => l0 | ⟨1, _⟩ => l1 | ⟨2, _⟩ => l2
    (List.finRange 3).any fun c => decide (matGet Sab a0 b0 - matGet lay b0 c ≤ 1)
  | _ => false

private def checkLayer1 (Sab Sac Sbc l0 : Mat3) : Bool :=
  let (s0, s1, s2) := Sab.2.1
  let (u0, u1, u2) := Sac.2.1
  let (p0, p1, p2) := Sab.2.2
  let (q0, q1, q2) := Sac.2.2
  let ((b00, b01, b02), (b10, b11, b12), (b20, b21, b22)) := Sbc
  let ((a00, a01, a02), (a10, a11, a12), (a20, a21, a22)) := l0
  (List.range (s0 + 1)).all fun t00 =>
    if !(t00 ≤ u0 && a00 + t00 ≤ b00 && ok2 t00 s0 u0 b00) then true
    else
      (List.range (s0 - t00 + 1)).all fun t01 =>
        let t02 := s0 - t00 - t01
        if !(t01 ≤ u1 && t02 ≤ u2 && a01 + t01 ≤ b01 && a02 + t02 ≤ b02 &&
             ok2 t01 s0 u1 b01 && ok2 t02 s0 u2 b02) then true
        else
          (List.range (s1 + 1)).all fun t10 =>
            if !(t00 + t10 ≤ u0 && a10 + t10 ≤ b10) then true
            else
              let t20 := u0 - t00 - t10
              if !(t20 ≤ s2 && a20 + t20 ≤ b20 && ok2 t10 s1 u0 b10 && ok2 t20 s2 u0 b20) then true
              else
                (List.range (s1 - t10 + 1)).all fun t11 =>
                  let t12 := s1 - t10 - t11
                  if !(t01 + t11 ≤ u1 && t02 + t12 ≤ u2 && a11 + t11 ≤ b11 && a12 + t12 ≤ b12) then true
                  else
                    let t21 := u1 - t01 - t11
                    let t22 := u2 - t02 - t12
                    if !(t20 + t21 + t22 == s2 && a21 + t21 ≤ b21 && a22 + t22 ≤ b22 &&
                         ok2 t11 s1 u1 b11 && ok2 t12 s1 u2 b12 &&
                         ok2 t21 s2 u1 b21 && ok2 t22 s2 u2 b22) then true
                    else
                      let l1 : Mat3 := ((t00, t01, t02), (t10, t11, t12), (t20, t21, t22))
                      let c00 := b00 - a00 - t00
                      let c01 := b01 - a01 - t01
                      let c02 := b02 - a02 - t02
                      let c10 := b10 - a10 - t10
                      let c11 := b11 - a11 - t11
                      let c12 := b12 - a12 - t12
                      let c20 := b20 - a20 - t20
                      let c21 := b21 - a21 - t21
                      let c22 := b22 - a22 - t22
                      if !(c00 + c01 + c02 == p0 && c10 + c11 + c12 == p1 && c20 + c21 + c22 == p2 &&
                           c00 + c10 + c20 == q0 && c01 + c11 + c21 == q1 && c02 + c12 + c22 == q2 &&
                           ok2 c00 p0 q0 b00 && ok2 c01 p0 q1 b01 && ok2 c02 p0 q2 b02 &&
                           ok2 c10 p1 q0 b10 && ok2 c11 p1 q1 b11 && ok2 c12 p1 q2 b12 &&
                           ok2 c20 p2 q0 b20 && ok2 c21 p2 q1 b21 && ok2 c22 p2 q2 b22) then true
                      else
                        let l2 : Mat3 := ((c00, c01, c02), (c10, c11, c12), (c20, c21, c22))
                        tensorGoodProp Sab l0 l1 l2

private def checkLayer0 (Sab Sac Sbc : Mat3) : Bool :=
  let (s0, s1, s2) := Sab.1
  let (u0, u1, u2) := Sac.1
  let ((b00, b01, b02), (b10, b11, b12), (b20, b21, b22)) := Sbc
  (List.range (s0 + 1)).all fun t00 =>
    if !(t00 ≤ u0 && t00 ≤ b00 && ok2 t00 s0 u0 b00) then true
    else
      (List.range (s0 - t00 + 1)).all fun t01 =>
        let t02 := s0 - t00 - t01
        if !(t01 ≤ u1 && t02 ≤ u2 && t01 ≤ b01 && t02 ≤ b02 &&
             ok2 t01 s0 u1 b01 && ok2 t02 s0 u2 b02) then true
        else
          (List.range (s1 + 1)).all fun t10 =>
            if !(t00 + t10 ≤ u0 && t10 ≤ b10) then true
            else
              let t20 := u0 - t00 - t10
              if !(t20 ≤ s2 && t20 ≤ b20 && ok2 t10 s1 u0 b10 && ok2 t20 s2 u0 b20) then true
              else
                (List.range (s1 - t10 + 1)).all fun t11 =>
                  let t12 := s1 - t10 - t11
                  if !(t01 + t11 ≤ u1 && t02 + t12 ≤ u2 && t11 ≤ b11 && t12 ≤ b12) then true
                  else
                    let t21 := u1 - t01 - t11
                    let t22 := u2 - t02 - t12
                    if !(t20 + t21 + t22 == s2 && t21 ≤ b21 && t22 ≤ b22 &&
                         ok2 t11 s1 u1 b11 && ok2 t12 s1 u2 b12 &&
                         ok2 t21 s2 u1 b21 && ok2 t22 s2 u2 b22) then true
                    else
                      checkLayer1 Sab Sac Sbc ((t00, t01, t02), (t10, t11, t12), (t20, t21, t22))

private def checkAllTriples : Bool :=
  goodMats.all fun Sab =>
    goodMats.all fun Sac =>
      if rsum3 Sab != rsum3 Sac then true
      else
        goodMats.all fun Sbc =>
          if csum3 Sab != rsum3 Sbc || csum3 Sac != csum3 Sbc then true
          else checkLayer0 Sab Sac Sbc

private theorem checkAllTriples_ok : checkAllTriples = true := by
  decide +kernel

private theorem matGet_matOfFn (f : Fin 3 → Fin 3 → ℕ) (i j : Fin 3) :
    matGet (matOfFn f) i j = f i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem tensorGoodProp_sound {t : Fin 3 → Fin 3 → Fin 3 → ℕ}
    (h : tensorGoodProp (matOfFn fun a b => t a b 0 + t a b 1 + t a b 2)
      (matOfFn (t 0)) (matOfFn (t 1)) (matOfFn (t 2)) = true) :
    ∃ a0 b0 c0 : Fin 3,
      5 ≤ t a0 b0 0 + t a0 b0 1 + t a0 b0 2 ∧
      (∀ a b : Fin 3, 5 ≤ t a b 0 + t a b 1 + t a b 2 → a = a0 ∧ b = b0) ∧
      (t a0 b0 0 + t a0 b0 1 + t a0 b0 2) - t a0 b0 c0 ≤ 1 := by
  unfold tensorGoodProp at h
  dsimp only at h
  set Sab := matOfFn fun a b => t a b 0 + t a b 1 + t a b 2
  set heavy := (List.finRange 3).flatMap fun a =>
    (List.finRange 3).filterMap fun b =>
      if 5 ≤ matGet Sab a b then some (a, b) else none
  have hmem_heavy : ∀ a b : Fin 3, (a, b) ∈ heavy ↔ 5 ≤ t a b 0 + t a b 1 + t a b 2 := by
    intro a b
    simp only [heavy, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨a', b', hb⟩
      split_ifs at hb with hle
      injection hb with hpair
      injection hpair with ha hb'
      subst ha; subst hb'
      simpa [Sab, matGet_matOfFn] using hle
    · intro hle
      refine ⟨a, b, ?_⟩
      rw [if_pos (by simpa [Sab, matGet_matOfFn] using hle)]
  cases hhv : heavy with
  | nil => rw [hhv] at h; exact Bool.noConfusion h
  | cons p rest =>
    cases rest with
    | cons _ _ => rw [hhv] at h; exact Bool.noConfusion h
    | nil =>
      rcases p with ⟨a0, b0⟩
      rw [hhv] at h
      dsimp only at h
      obtain ⟨c0, _, hc0⟩ := List.any_eq_true.mp h
      have hge5 : 5 ≤ t a0 b0 0 + t a0 b0 1 + t a0 b0 2 :=
        (hmem_heavy a0 b0).mp (by rw [hhv]; exact List.mem_cons_self)
      have huniq : ∀ a b : Fin 3, 5 ≤ t a b 0 + t a b 1 + t a b 2 → a = a0 ∧ b = b0 := by
        intro a b hab
        have hmem := (hmem_heavy a b).mpr hab
        rw [hhv, List.mem_singleton] at hmem
        exact Prod.mk.inj hmem
      have hdiff : (t a0 b0 0 + t a0 b0 1 + t a0 b0 2) - t a0 b0 c0 ≤ 1 := by
        have hc0' := of_decide_eq_true hc0
        rw [matGet_matOfFn] at hc0'
        fin_cases a0 <;> simpa [matGet_matOfFn] using hc0'
      exact ⟨a0, b0, c0, hge5, huniq, hdiff⟩

private theorem tensor_heavy_sorted (t : Fin 3 → Fin 3 → Fin 3 → ℕ)
    (sab sac sbc : Fin 3 → Fin 3 → ℕ)
    (hsab : ∀ a b, sab a b = t a b 0 + t a b 1 + t a b 2)
    (hsac : ∀ a c, sac a c = t a 0 c + t a 1 c + t a 2 c)
    (hsbc : ∀ b c, sbc b c = t 0 b c + t 1 b c + t 2 b c)
    (hr : ∀ a, 7 ≤ sab a 0 + sab a 1 + sab a 2)
    (hc : ∀ b, 7 ≤ sab 0 b + sab 1 b + sab 2 b)
    (hd : ∀ c, 7 ≤ sac 0 c + sac 1 c + sac 2 c)
    (hrs : sab 0 0 + sab 0 1 + sab 0 2 ≤ sab 1 0 + sab 1 1 + sab 1 2 ∧
           sab 1 0 + sab 1 1 + sab 1 2 ≤ sab 2 0 + sab 2 1 + sab 2 2)
    (hcs : sab 0 0 + sab 1 0 + sab 2 0 ≤ sab 0 1 + sab 1 1 + sab 2 1 ∧
           sab 0 1 + sab 1 1 + sab 2 1 ≤ sab 0 2 + sab 1 2 + sab 2 2)
    (hds : sac 0 0 + sac 1 0 + sac 2 0 ≤ sac 0 1 + sac 1 1 + sac 2 1 ∧
           sac 0 1 + sac 1 1 + sac 2 1 ≤ sac 0 2 + sac 1 2 + sac 2 2)
    (htot : (sab 0 0 + sab 0 1 + sab 0 2) + (sab 1 0 + sab 1 1 + sab 1 2) +
            (sab 2 0 + sab 2 1 + sab 2 2) ≤ 26)
    (hok_ab : ∀ a b, 27 + 2 * sab a b ≤ cov3 (sab a b) +
      (sab a 0 + sab a 1 + sab a 2) + (sab 0 b + sab 1 b + sab 2 b))
    (hok_ac : ∀ a c, 27 + 2 * sac a c ≤ cov3 (sac a c) +
      (sac a 0 + sac a 1 + sac a 2) + (sac 0 c + sac 1 c + sac 2 c))
    (hok_bc : ∀ b c, 27 + 2 * sbc b c ≤ cov3 (sbc b c) +
      (sbc b 0 + sbc b 1 + sbc b 2) + (sbc 0 c + sbc 1 c + sbc 2 c))
    (hok2 : ∀ a b c, 9 + 3 * t a b c ≤ cov2 (t a b c) + sab a b + sac a c + sbc b c) :
    ∃ a0 b0 c0 : Fin 3,
      5 ≤ sab a0 b0 ∧
      (∀ a b : Fin 3, 5 ≤ sab a b → a = a0 ∧ b = b0) ∧
      sab a0 b0 - t a0 b0 c0 ≤ 1 := by
  have hr_eq : ∀ a, sac a 0 + sac a 1 + sac a 2 = sab a 0 + sab a 1 + sab a 2 := fun a => by
    simp only [hsab, hsac]; omega
  have hc_eq : ∀ b, sbc b 0 + sbc b 1 + sbc b 2 = sab 0 b + sab 1 b + sab 2 b := fun b => by
    simp only [hsab, hsbc]; omega
  have hd_eq : ∀ c, sbc 0 c + sbc 1 c + sbc 2 c = sac 0 c + sac 1 c + sac 2 c := fun c => by
    simp only [hsac, hsbc]; omega
  have hSab_mem : matOfFn sab ∈ goodMats :=
    mat_mem_goodMats sab hr hc hrs hcs htot hok_ab
  have hSac_mem : matOfFn sac ∈ goodMats :=
    mat_mem_goodMats sac (fun a => by rw [hr_eq]; exact hr a) hd
      (by simp only [hr_eq]; exact hrs) hds (by simp only [hr_eq]; exact htot) hok_ac
  have hSbc_mem : matOfFn sbc ∈ goodMats :=
    mat_mem_goodMats sbc (fun b => by rw [hc_eq]; exact hc b) (fun c => by rw [hd_eq]; exact hd c)
      (by simp only [hc_eq]; exact hcs) (by simp only [hd_eq]; exact hds)
      (by simp only [hc_eq]; omega) hok_bc
  have h1 := List.all_eq_true.mp checkAllTriples_ok (matOfFn sab) hSab_mem
  have h2 := List.all_eq_true.mp h1 (matOfFn sac) hSac_mem
  have hrsum_eq : rsum3 (matOfFn sab) = rsum3 (matOfFn sac) := by
    simp only [rsum3, matOfFn, hr_eq]
  have hne1 : (rsum3 (matOfFn sab) != rsum3 (matOfFn sac)) = false := by simp [hrsum_eq]
  simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (matOfFn sbc) hSbc_mem
  have hcsum_eq1 : csum3 (matOfFn sab) = rsum3 (matOfFn sbc) := by
    simp only [csum3, rsum3, matOfFn, hc_eq]
  have hcsum_eq2 : csum3 (matOfFn sac) = csum3 (matOfFn sbc) := by
    simp only [csum3, matOfFn, hd_eq]
  have hne2 : (csum3 (matOfFn sab) != rsum3 (matOfFn sbc) ||
      csum3 (matOfFn sac) != csum3 (matOfFn sbc)) = false := by
    simp [hcsum_eq1, hcsum_eq2]
  simp only [hne2, Bool.false_eq_true, ↓reduceIte] at h3
  -- Unpack checkLayer0 at layer 0 = matOfFn (t 0)
  unfold checkLayer0 at h3
  dsimp only [matOfFn] at h3
  have h00 := List.all_eq_true.mp h3 (t 0 0 0) (List.mem_range.mpr (by have := hsab 0 0; omega))
  have h00_cond : (t 0 0 0 ≤ sac 0 0 && t 0 0 0 ≤ sbc 0 0 &&
      ok2 (t 0 0 0) (sab 0 0) (sac 0 0) (sbc 0 0)) = true := by
    simp [decide_eq_true (by have := hsac 0 0; omega : t 0 0 0 ≤ sac 0 0),
          decide_eq_true (by have := hsbc 0 0; omega : t 0 0 0 ≤ sbc 0 0),
          ok2, hok2 0 0 0]
  simp only [h00_cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h00
  have h01 := List.all_eq_true.mp h00 (t 0 0 1) (List.mem_range.mpr (by have := hsab 0 0; omega))
  have ht002 : sab 0 0 - t 0 0 0 - t 0 0 1 = t 0 0 2 := by have := hsab 0 0; omega
  try dsimp only at h01
  rw [ht002] at h01
  have h01_cond : (t 0 0 1 ≤ sac 0 1 && t 0 0 2 ≤ sac 0 2 && t 0 0 1 ≤ sbc 0 1 && t 0 0 2 ≤ sbc 0 2 &&
      ok2 (t 0 0 1) (sab 0 0) (sac 0 1) (sbc 0 1) &&
      ok2 (t 0 0 2) (sab 0 0) (sac 0 2) (sbc 0 2)) = true := by
    simp [decide_eq_true (by have := hsac 0 1; omega : t 0 0 1 ≤ sac 0 1),
          decide_eq_true (by have := hsac 0 2; omega : t 0 0 2 ≤ sac 0 2),
          decide_eq_true (by have := hsbc 0 1; omega : t 0 0 1 ≤ sbc 0 1),
          decide_eq_true (by have := hsbc 0 2; omega : t 0 0 2 ≤ sbc 0 2),
          ok2, hok2 0 0 1, hok2 0 0 2]
  simp only [h01_cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h01
  have h10 := List.all_eq_true.mp h01 (t 0 1 0) (List.mem_range.mpr (by have := hsab 0 1; omega))
  have h10_cond1 : (t 0 0 0 + t 0 1 0 ≤ sac 0 0 && t 0 1 0 ≤ sbc 1 0) = true := by
    simp [decide_eq_true (by have := hsac 0 0; omega : t 0 0 0 + t 0 1 0 ≤ sac 0 0),
          decide_eq_true (by have := hsbc 1 0; omega : t 0 1 0 ≤ sbc 1 0)]
  simp only [h10_cond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h10
  have ht020 : sac 0 0 - t 0 0 0 - t 0 1 0 = t 0 2 0 := by have := hsac 0 0; omega
  rw [ht020] at h10
  have h10_cond2 : (t 0 2 0 ≤ sab 0 2 && t 0 2 0 ≤ sbc 2 0 &&
      ok2 (t 0 1 0) (sab 0 1) (sac 0 0) (sbc 1 0) &&
      ok2 (t 0 2 0) (sab 0 2) (sac 0 0) (sbc 2 0)) = true := by
    simp [decide_eq_true (by have := hsab 0 2; omega : t 0 2 0 ≤ sab 0 2),
          decide_eq_true (by have := hsbc 2 0; omega : t 0 2 0 ≤ sbc 2 0),
          ok2, hok2 0 1 0, hok2 0 2 0]
  simp only [h10_cond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h10
  have h11 := List.all_eq_true.mp h10 (t 0 1 1) (List.mem_range.mpr (by have := hsab 0 1; omega))
  have ht012 : sab 0 1 - t 0 1 0 - t 0 1 1 = t 0 1 2 := by have := hsab 0 1; omega
  try dsimp only at h11
  rw [ht012] at h11
  have h11_cond1 : (t 0 0 1 + t 0 1 1 ≤ sac 0 1 && t 0 0 2 + t 0 1 2 ≤ sac 0 2 &&
      t 0 1 1 ≤ sbc 1 1 && t 0 1 2 ≤ sbc 1 2) = true := by
    simp [decide_eq_true (by have := hsac 0 1; omega : t 0 0 1 + t 0 1 1 ≤ sac 0 1),
          decide_eq_true (by have := hsac 0 2; omega : t 0 0 2 + t 0 1 2 ≤ sac 0 2),
          decide_eq_true (by have := hsbc 1 1; omega : t 0 1 1 ≤ sbc 1 1),
          decide_eq_true (by have := hsbc 1 2; omega : t 0 1 2 ≤ sbc 1 2)]
  simp only [h11_cond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h11
  have ht021 : sac 0 1 - t 0 0 1 - t 0 1 1 = t 0 2 1 := by have := hsac 0 1; omega
  have ht022 : sac 0 2 - t 0 0 2 - t 0 1 2 = t 0 2 2 := by have := hsac 0 2; omega
  rw [ht021, ht022] at h11
  have h11_cond2 : (t 0 2 0 + t 0 2 1 + t 0 2 2 == sab 0 2 && t 0 2 1 ≤ sbc 2 1 &&
      t 0 2 2 ≤ sbc 2 2 &&
      ok2 (t 0 1 1) (sab 0 1) (sac 0 1) (sbc 1 1) &&
      ok2 (t 0 1 2) (sab 0 1) (sac 0 2) (sbc 1 2) &&
      ok2 (t 0 2 1) (sab 0 2) (sac 0 1) (sbc 2 1) &&
      ok2 (t 0 2 2) (sab 0 2) (sac 0 2) (sbc 2 2)) = true := by
    simp [beq_iff_eq.mpr (hsab 0 2).symm,
          decide_eq_true (by have := hsbc 2 1; omega : t 0 2 1 ≤ sbc 2 1),
          decide_eq_true (by have := hsbc 2 2; omega : t 0 2 2 ≤ sbc 2 2),
          ok2, hok2 0 1 1, hok2 0 1 2, hok2 0 2 1, hok2 0 2 2]
  simp only [h11_cond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h11
  -- Unpack checkLayer1 at layer 1 = matOfFn (t 1)
  unfold checkLayer1 at h11
  dsimp only at h11
  have k00 := List.all_eq_true.mp h11 (t 1 0 0) (List.mem_range.mpr (by have := hsab 1 0; omega))
  have k00_cond : (t 1 0 0 ≤ sac 1 0 && t 0 0 0 + t 1 0 0 ≤ sbc 0 0 &&
      ok2 (t 1 0 0) (sab 1 0) (sac 1 0) (sbc 0 0)) = true := by
    simp [decide_eq_true (by have := hsac 1 0; omega : t 1 0 0 ≤ sac 1 0),
          decide_eq_true (by have := hsbc 0 0; omega : t 0 0 0 + t 1 0 0 ≤ sbc 0 0),
          ok2, hok2 1 0 0]
  simp only [k00_cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k00
  have k01 := List.all_eq_true.mp k00 (t 1 0 1) (List.mem_range.mpr (by have := hsab 1 0; omega))
  have ht102 : sab 1 0 - t 1 0 0 - t 1 0 1 = t 1 0 2 := by have := hsab 1 0; omega
  try dsimp only at k01
  rw [ht102] at k01
  have k01_cond : (t 1 0 1 ≤ sac 1 1 && t 1 0 2 ≤ sac 1 2 &&
      t 0 0 1 + t 1 0 1 ≤ sbc 0 1 && t 0 0 2 + t 1 0 2 ≤ sbc 0 2 &&
      ok2 (t 1 0 1) (sab 1 0) (sac 1 1) (sbc 0 1) &&
      ok2 (t 1 0 2) (sab 1 0) (sac 1 2) (sbc 0 2)) = true := by
    simp [decide_eq_true (by have := hsac 1 1; omega : t 1 0 1 ≤ sac 1 1),
          decide_eq_true (by have := hsac 1 2; omega : t 1 0 2 ≤ sac 1 2),
          decide_eq_true (by have := hsbc 0 1; omega : t 0 0 1 + t 1 0 1 ≤ sbc 0 1),
          decide_eq_true (by have := hsbc 0 2; omega : t 0 0 2 + t 1 0 2 ≤ sbc 0 2),
          ok2, hok2 1 0 1, hok2 1 0 2]
  simp only [k01_cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k01
  have k10 := List.all_eq_true.mp k01 (t 1 1 0) (List.mem_range.mpr (by have := hsab 1 1; omega))
  have k10_cond1 : (t 1 0 0 + t 1 1 0 ≤ sac 1 0 && t 0 1 0 + t 1 1 0 ≤ sbc 1 0) = true := by
    simp [decide_eq_true (by have := hsac 1 0; omega : t 1 0 0 + t 1 1 0 ≤ sac 1 0),
          decide_eq_true (by have := hsbc 1 0; omega : t 0 1 0 + t 1 1 0 ≤ sbc 1 0)]
  simp only [k10_cond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k10
  have ht120 : sac 1 0 - t 1 0 0 - t 1 1 0 = t 1 2 0 := by have := hsac 1 0; omega
  rw [ht120] at k10
  have k10_cond2 : (t 1 2 0 ≤ sab 1 2 && t 0 2 0 + t 1 2 0 ≤ sbc 2 0 &&
      ok2 (t 1 1 0) (sab 1 1) (sac 1 0) (sbc 1 0) &&
      ok2 (t 1 2 0) (sab 1 2) (sac 1 0) (sbc 2 0)) = true := by
    simp [decide_eq_true (by have := hsab 1 2; omega : t 1 2 0 ≤ sab 1 2),
          decide_eq_true (by have := hsbc 2 0; omega : t 0 2 0 + t 1 2 0 ≤ sbc 2 0),
          ok2, hok2 1 1 0, hok2 1 2 0]
  simp only [k10_cond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k10
  have k11 := List.all_eq_true.mp k10 (t 1 1 1) (List.mem_range.mpr (by have := hsab 1 1; omega))
  have ht112 : sab 1 1 - t 1 1 0 - t 1 1 1 = t 1 1 2 := by have := hsab 1 1; omega
  try dsimp only at k11
  rw [ht112] at k11
  have k11_cond1 : (t 1 0 1 + t 1 1 1 ≤ sac 1 1 && t 1 0 2 + t 1 1 2 ≤ sac 1 2 &&
      t 0 1 1 + t 1 1 1 ≤ sbc 1 1 && t 0 1 2 + t 1 1 2 ≤ sbc 1 2) = true := by
    simp [decide_eq_true (by have := hsac 1 1; omega : t 1 0 1 + t 1 1 1 ≤ sac 1 1),
          decide_eq_true (by have := hsac 1 2; omega : t 1 0 2 + t 1 1 2 ≤ sac 1 2),
          decide_eq_true (by have := hsbc 1 1; omega : t 0 1 1 + t 1 1 1 ≤ sbc 1 1),
          decide_eq_true (by have := hsbc 1 2; omega : t 0 1 2 + t 1 1 2 ≤ sbc 1 2)]
  simp only [k11_cond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k11
  have ht121 : sac 1 1 - t 1 0 1 - t 1 1 1 = t 1 2 1 := by have := hsac 1 1; omega
  have ht122 : sac 1 2 - t 1 0 2 - t 1 1 2 = t 1 2 2 := by have := hsac 1 2; omega
  rw [ht121, ht122] at k11
  have k11_cond2 : (t 1 2 0 + t 1 2 1 + t 1 2 2 == sab 1 2 &&
      t 0 2 1 + t 1 2 1 ≤ sbc 2 1 && t 0 2 2 + t 1 2 2 ≤ sbc 2 2 &&
      ok2 (t 1 1 1) (sab 1 1) (sac 1 1) (sbc 1 1) &&
      ok2 (t 1 1 2) (sab 1 1) (sac 1 2) (sbc 1 2) &&
      ok2 (t 1 2 1) (sab 1 2) (sac 1 1) (sbc 2 1) &&
      ok2 (t 1 2 2) (sab 1 2) (sac 1 2) (sbc 2 2)) = true := by
    simp [beq_iff_eq.mpr (hsab 1 2).symm,
          decide_eq_true (by have := hsbc 2 1; omega : t 0 2 1 + t 1 2 1 ≤ sbc 2 1),
          decide_eq_true (by have := hsbc 2 2; omega : t 0 2 2 + t 1 2 2 ≤ sbc 2 2),
          ok2, hok2 1 1 1, hok2 1 1 2, hok2 1 2 1, hok2 1 2 2]
  simp only [k11_cond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k11
  have ht200 : sbc 0 0 - t 0 0 0 - t 1 0 0 = t 2 0 0 := by have := hsbc 0 0; omega
  have ht201 : sbc 0 1 - t 0 0 1 - t 1 0 1 = t 2 0 1 := by have := hsbc 0 1; omega
  have ht202 : sbc 0 2 - t 0 0 2 - t 1 0 2 = t 2 0 2 := by have := hsbc 0 2; omega
  have ht210 : sbc 1 0 - t 0 1 0 - t 1 1 0 = t 2 1 0 := by have := hsbc 1 0; omega
  have ht211 : sbc 1 1 - t 0 1 1 - t 1 1 1 = t 2 1 1 := by have := hsbc 1 1; omega
  have ht212 : sbc 1 2 - t 0 1 2 - t 1 1 2 = t 2 1 2 := by have := hsbc 1 2; omega
  have ht220 : sbc 2 0 - t 0 2 0 - t 1 2 0 = t 2 2 0 := by have := hsbc 2 0; omega
  have ht221 : sbc 2 1 - t 0 2 1 - t 1 2 1 = t 2 2 1 := by have := hsbc 2 1; omega
  have ht222 : sbc 2 2 - t 0 2 2 - t 1 2 2 = t 2 2 2 := by have := hsbc 2 2; omega
  rw [ht200, ht201, ht202, ht210, ht211, ht212, ht220, ht221, ht222] at k11
  have k2_cond : (t 2 0 0 + t 2 0 1 + t 2 0 2 == sab 2 0 &&
      t 2 1 0 + t 2 1 1 + t 2 1 2 == sab 2 1 &&
      t 2 2 0 + t 2 2 1 + t 2 2 2 == sab 2 2 &&
      t 2 0 0 + t 2 1 0 + t 2 2 0 == sac 2 0 &&
      t 2 0 1 + t 2 1 1 + t 2 2 1 == sac 2 1 &&
      t 2 0 2 + t 2 1 2 + t 2 2 2 == sac 2 2 &&
      ok2 (t 2 0 0) (sab 2 0) (sac 2 0) (sbc 0 0) &&
      ok2 (t 2 0 1) (sab 2 0) (sac 2 1) (sbc 0 1) &&
      ok2 (t 2 0 2) (sab 2 0) (sac 2 2) (sbc 0 2) &&
      ok2 (t 2 1 0) (sab 2 1) (sac 2 0) (sbc 1 0) &&
      ok2 (t 2 1 1) (sab 2 1) (sac 2 1) (sbc 1 1) &&
      ok2 (t 2 1 2) (sab 2 1) (sac 2 2) (sbc 1 2) &&
      ok2 (t 2 2 0) (sab 2 2) (sac 2 0) (sbc 2 0) &&
      ok2 (t 2 2 1) (sab 2 2) (sac 2 1) (sbc 2 1) &&
      ok2 (t 2 2 2) (sab 2 2) (sac 2 2) (sbc 2 2)) = true := by
    simp [beq_iff_eq.mpr (hsab 2 0).symm, beq_iff_eq.mpr (hsab 2 1).symm,
          beq_iff_eq.mpr (hsab 2 2).symm, beq_iff_eq.mpr (hsac 2 0).symm,
          beq_iff_eq.mpr (hsac 2 1).symm, beq_iff_eq.mpr (hsac 2 2).symm,
          ok2, hok2 2 0 0, hok2 2 0 1, hok2 2 0 2, hok2 2 1 0, hok2 2 1 1,
          hok2 2 1 2, hok2 2 2 0, hok2 2 2 1, hok2 2 2 2]
  simp only [k2_cond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at k11
  have hSab_eq : ((sab 0 0, sab 0 1, sab 0 2), (sab 1 0, sab 1 1, sab 1 2),
      (sab 2 0, sab 2 1, sab 2 2)) =
      matOfFn (fun a b => t a b 0 + t a b 1 + t a b 2) := by
    simp only [matOfFn, hsab]
  rw [hSab_eq] at k11
  obtain ⟨a0, b0, c0, hge5, huniq, hdiff⟩ := tensorGoodProp_sound k11
  exact ⟨a0, b0, c0, by rw [hsab]; exact hge5,
    fun a b hab => huniq a b (by rw [← hsab]; exact hab), by rw [hsab]; exact hdiff⟩

private theorem exists_perm_sorted (f : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  have hs01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · rw [hs12_0, Equiv.swap_apply_left]; exact h02
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
      · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, ?_, ?_⟩
        · change f (Equiv.swap 0 2 (Equiv.swap 1 2 0)) ≤ f (Equiv.swap 0 2 (Equiv.swap 1 2 1))
          rw [hs12_0, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
        · change f (Equiv.swap 0 2 (Equiv.swap 1 2 1)) ≤ f (Equiv.swap 0 2 (Equiv.swap 1 2 2))
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_right, hs02_1]; exact h01
  · by_cases h02 : f 0 ≤ f 2
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_right, hs01_2]; exact h02
    · by_cases h12 : f 1 ≤ f 2
      · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩
        · change f (Equiv.swap 0 1 (Equiv.swap 1 2 0)) ≤ f (Equiv.swap 0 1 (Equiv.swap 1 2 1))
          rw [hs12_0, Equiv.swap_apply_left, Equiv.swap_apply_left, hs01_2]; exact h12
        · change f (Equiv.swap 0 1 (Equiv.swap 1 2 1)) ≤ f (Equiv.swap 0 1 (Equiv.swap 1 2 2))
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hs01_2, Equiv.swap_apply_right]; omega
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · rw [Equiv.swap_apply_left, hs02_1]; omega
        · rw [hs02_1, Equiv.swap_apply_right]; omega

private theorem perm_sum3 (g : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    g (σ 0) + g (σ 1) + g (σ 2) = g 0 + g 1 + g 2 := by
  have h1 := Equiv.sum_comp σ g
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1
  exact h1

private theorem slice_triple_heavy (C : Finset (Fin 5 → Fin 3)) (hc : IsCoveringCode 5 C)
    (hC : C.card ≤ 26) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a0 b0 c0 : Fin 3,
      5 ≤ S2 C i j a0 b0 ∧
      (∀ a b : Fin 3, 5 ≤ S2 C i j a b → a = a0 ∧ b = b0) ∧
      S2 C i j a0 b0 - T3 C i j k a0 b0 c0 ≤ 1 := by
  obtain ⟨σi, hσi⟩ := exists_perm_sorted (H C i)
  obtain ⟨σj, hσj⟩ := exists_perm_sorted (H C j)
  obtain ⟨σk, hσk⟩ := exists_perm_sorted (H C k)
  let t : Fin 3 → Fin 3 → Fin 3 → ℕ := fun a b d => T3 C i j k (σi a) (σj b) (σk d)
  let sab : Fin 3 → Fin 3 → ℕ := fun a b => S2 C i j (σi a) (σj b)
  let sac : Fin 3 → Fin 3 → ℕ := fun a d => S2 C i k (σi a) (σk d)
  let sbc : Fin 3 → Fin 3 → ℕ := fun b d => S2 C j k (σj b) (σk d)
  have hsab : ∀ a b, sab a b = t a b 0 + t a b 1 + t a b 2 := fun a b => by
    dsimp only [sab, t]
    rw [perm_sum3 (fun d => T3 C i j k (σi a) (σj b) d) σk]
    exact (sum_T3_third C i j k (σi a) (σj b)).symm
  have hsac : ∀ a d, sac a d = t a 0 d + t a 1 d + t a 2 d := fun a d => by
    dsimp only [sac, t]
    rw [perm_sum3 (fun b => T3 C i j k (σi a) b (σk d)) σj]
    exact (sum_T3_second C i j k (σi a) (σk d)).symm
  have hsbc : ∀ b d, sbc b d = t 0 b d + t 1 b d + t 2 b d := fun b d => by
    dsimp only [sbc, t]
    rw [perm_sum3 (fun a => T3 C i j k a (σj b) (σk d)) σi]
    exact (sum_T3_first C i j k (σj b) (σk d)).symm
  have hr_id : ∀ a, sab a 0 + sab a 1 + sab a 2 = H C i (σi a) := fun a => by
    dsimp only [sab]
    rw [perm_sum3 (fun b => S2 C i j (σi a) b) σj]
    exact sum_S2_right C i j (σi a)
  have hc_id : ∀ b, sab 0 b + sab 1 b + sab 2 b = H C j (σj b) := fun b => by
    dsimp only [sab]
    rw [perm_sum3 (fun a => S2 C i j a (σj b)) σi]
    exact sum_S2_left C i j (σj b)
  have hd_id : ∀ d, sac 0 d + sac 1 d + sac 2 d = H C k (σk d) := fun d => by
    dsimp only [sac]
    rw [perm_sum3 (fun a => S2 C i k a (σk d)) σi]
    exact sum_S2_left C i k (σk d)
  have hrc_id : ∀ a, sac a 0 + sac a 1 + sac a 2 = H C i (σi a) := fun a => by
    dsimp only [sac]
    rw [perm_sum3 (fun d => S2 C i k (σi a) d) σk]
    exact sum_S2_right C i k (σi a)
  have hbc_r_id : ∀ b, sbc b 0 + sbc b 1 + sbc b 2 = H C j (σj b) := fun b => by
    dsimp only [sbc]
    rw [perm_sum3 (fun d => S2 C j k (σj b) d) σk]
    exact sum_S2_right C j k (σj b)
  have hbc_c_id : ∀ d, sbc 0 d + sbc 1 d + sbc 2 d = H C k (σk d) := fun d => by
    dsimp only [sbc]
    rw [perm_sum3 (fun b => S2 C j k b (σk d)) σj]
    exact sum_S2_left C j k (σk d)
  have htot : (sab 0 0 + sab 0 1 + sab 0 2) + (sab 1 0 + sab 1 1 + sab 1 2) +
      (sab 2 0 + sab 2 1 + sab 2 2) ≤ 26 := by
    rw [hr_id 0, hr_id 1, hr_id 2, perm_sum3 (H C i) σi, sum_H]
    exact hC
  obtain ⟨a0, b0, c0, hge5, huniq, hdiff⟩ := tensor_heavy_sorted t sab sac sbc
    hsab hsac hsbc
    (fun a => by rw [hr_id]; exact hyperplane_ge_seven C hc hC i (σi a))
    (fun b => by rw [hc_id]; exact hyperplane_ge_seven C hc hC j (σj b))
    (fun d => by rw [hd_id]; exact hyperplane_ge_seven C hc hC k (σk d))
    (by simp only [hr_id]; exact hσi)
    (by simp only [hc_id]; exact hσj)
    (by simp only [hd_id]; exact hσk)
    htot
    (fun a b => by rw [hr_id, hc_id]; exact slice2_bound C hc hij (σi a) (σj b))
    (fun a d => by rw [hrc_id, hd_id]; exact slice2_bound C hc hik (σi a) (σk d))
    (fun b d => by rw [hbc_r_id, hbc_c_id]; exact slice2_bound C hc hjk (σj b) (σk d))
    (fun a b d => slice3_bound C hc hij hik hjk (σi a) (σj b) (σk d))
  refine ⟨σi a0, σj b0, σk c0, hge5, ?_, hdiff⟩
  intro a b hab
  have h := huniq (σi.symm a) (σj.symm b) (by simpa [sab] using hab)
  exact ⟨by rw [← h.1, Equiv.apply_symm_apply], by rw [← h.2, Equiv.apply_symm_apply]⟩

-- Part 4: Final pigeonhole contradiction proving K_3(5, 1) >= 27

private theorem kamps_van_lint (C : Finset (Fin 5 → Fin 3)) (hc : IsCoveringCode 5 C) :
    27 ≤ C.card := by
  by_contra hlt
  have hC : C.card ≤ 26 := by omega
  obtain ⟨a0, a1, a2, hge5, huniq01, hdiff2⟩ :=
    slice_triple_heavy C hc hC (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨a0', a1', a3, hge5', _, hdiff3⟩ :=
    slice_triple_heavy C hc hC (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
  obtain ⟨a0'', a1'', a4, hge5'', _, hdiff4⟩ :=
    slice_triple_heavy C hc hC (i := 0) (j := 1) (k := 4) (by decide) (by decide) (by decide)
  obtain ⟨ha0', ha1'⟩ := huniq01 a0' a1' hge5'
  obtain ⟨ha0'', ha1''⟩ := huniq01 a0'' a1'' hge5''
  rw [ha0', ha1'] at hdiff3
  rw [ha0'', ha1''] at hdiff4
  let w : Fin 5 → Fin 3 := fun m =>
    match m with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
    | ⟨3, _⟩ => a3
    | ⟨4, _⟩ => a4
  let A := C.filter (fun c => c 0 = a0 ∧ c 1 = a1)
  let B2 := A.filter (fun c => c 2 ≠ a2)
  let B3 := A.filter (fun c => c 3 ≠ a3)
  let B4 := A.filter (fun c => c 4 ≠ a4)
  have hsub : A ⊆ {w} ∪ B2 ∪ B3 ∪ B4 := by
    intro c hcA
    have hc0 : c 0 = a0 := (Finset.mem_filter.mp hcA).2.1
    have hc1 : c 1 = a1 := (Finset.mem_filter.mp hcA).2.2
    by_cases hc2 : c 2 = a2
    · by_cases hc3 : c 3 = a3
      · by_cases hc4 : c 4 = a4
        · have hcw : c = w := by
            funext m
            fin_cases m <;> assumption
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_singleton.mpr hcw)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcA, hc4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcA, hc3⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hcA, hc2⟩)))
  have hB2 : B2.card ≤ 1 := by
    have hsp : (A.filter (fun c => c 2 = a2)).card + B2.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have heq : (A.filter (fun c => c 2 = a2)).card = T3 C 0 1 2 a0 a1 a2 := by
      congr 1; ext c; simp [A, and_assoc]
    change B2.card ≤ 1
    rw [heq] at hsp
    change 5 ≤ A.card at hge5
    change A.card - T3 C 0 1 2 a0 a1 a2 ≤ 1 at hdiff2
    omega
  have hB3 : B3.card ≤ 1 := by
    have hsp : (A.filter (fun c => c 3 = a3)).card + B3.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have heq : (A.filter (fun c => c 3 = a3)).card = T3 C 0 1 3 a0 a1 a3 := by
      congr 1; ext c; simp [A, and_assoc]
    rw [heq] at hsp
    change A.card - T3 C 0 1 3 a0 a1 a3 ≤ 1 at hdiff3
    omega
  have hB4 : B4.card ≤ 1 := by
    have hsp : (A.filter (fun c => c 4 = a4)).card + B4.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have heq : (A.filter (fun c => c 4 = a4)).card = T3 C 0 1 4 a0 a1 a4 := by
      congr 1; ext c; simp [A, and_assoc]
    rw [heq] at hsp
    change A.card - T3 C 0 1 4 a0 a1 a4 ≤ 1 at hdiff4
    omega
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  simp only [Finset.card_singleton] at hcard
  change 5 ≤ A.card at hge5
  omega

end KampsVanLint5

theorem OMA.solution : OMA.R_oeis_a004044_R1_H1_R1.H1 := by
  intro C hc _ _ hle _ _ _
  have := KampsVanLint5.kamps_van_lint C hc
  omega
