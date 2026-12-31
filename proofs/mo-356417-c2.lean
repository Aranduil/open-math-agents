import OMAStatements.S_mo_356417_c2

open OMA.S_mo_356417_c2
open scoped BigOperators

private theorem oma_bound (d i : ℕ) (B : Finset ℕ)
    (hi : 1 ≤ i) (hid : i ≤ d) (hB : B ⊆ Finset.Icc 1 d)
    (hne : i ∉ B) :
    (∏ j ∈ B, ((j - i) + (i - j))) ≤ (d + 1).factorial := by
  classical
  let L := B.filter (· < i)
  let U := B.filter (i < ·)
  have hLU : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact (not_lt_of_ge (Finset.mem_filter.mp hj).2.le) (Finset.mem_filter.mp hk).2
  have hsplit : L ∪ U = B := by
    ext j
    simp only [L, U, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hj
      rcases lt_or_gt_of_ne (show j ≠ i from fun e => hne (e ▸ hj)) with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
  have hfact (k : ℕ) : (∏ x ∈ Finset.Icc 1 k, x) = k.factorial := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact Finset.prod_Ico_id_eq_factorial k
  have hL : (∏ j ∈ L, ((j - i) + (i - j))) ≤ (i - 1).factorial := by
    rw [← hfact]
    let M := L.image (fun j => i - j)
    have hM : M ⊆ Finset.Icc 1 (i - 1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hjB, hjlt⟩ := Finset.mem_filter.mp hj
      have hj1 := (Finset.mem_Icc.mp (hB hjB)).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      _ = ∏ x ∈ M, x := by
        rw [Finset.prod_image]
        · apply Finset.prod_congr rfl
          intro j hj
          have := (Finset.mem_filter.mp hj).2
          omega
        · intro x hx y hy he
          dsimp at he
          have := (Finset.mem_filter.mp hx).2
          have := (Finset.mem_filter.mp hy).2
          omega
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hM (fun x _ => Nat.zero_le x)
        (fun x hx _ => (Finset.mem_Icc.mp hx).1)
  have hU : (∏ j ∈ U, ((j - i) + (i - j))) ≤ (d - i).factorial := by
    rw [← hfact]
    let M := U.image (fun j => j - i)
    have hM : M ⊆ Finset.Icc 1 (d - i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hjB, hjlt⟩ := Finset.mem_filter.mp hj
      have hjd := (Finset.mem_Icc.mp (hB hjB)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      _ = ∏ x ∈ M, x := by
        rw [Finset.prod_image]
        · apply Finset.prod_congr rfl
          intro j hj
          have := (Finset.mem_filter.mp hj).2
          omega
        · intro x hx y hy he
          dsimp at he
          have := (Finset.mem_filter.mp hx).2
          have := (Finset.mem_filter.mp hy).2
          omega
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hM (fun x _ => Nat.zero_le x)
        (fun x hx _ => (Finset.mem_Icc.mp hx).1)
  rw [← hsplit, Finset.prod_union hLU]
  exact (Nat.mul_le_mul hL hU).trans
    ((Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_dvd_factorial (by omega))))

private theorem oma_subset (d n : ℕ) (hn : (d + 1).factorial < n)
    (S T : Finset ℕ) (hS : S ⊆ Finset.Icc 1 d) (hT : T ⊆ Finset.Icc 1 d)
    (h : (∏ j ∈ S, (n+j)) = (∏ j ∈ T, (n+j))) : S ⊆ T := by
  classical
  intro i hi
  by_contra hit
  let B := T \ S
  have hi' := Finset.mem_Icc.mp (hS hi)
  have hcancel : (∏ j ∈ S \ T, (n+j)) = ∏ j ∈ B, (n+j) := by
    have eS := Finset.prod_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S)
      (f := fun j => n+j)
    have eT := Finset.prod_sdiff (Finset.inter_subset_right : S ∩ T ⊆ T)
      (f := fun j => n+j)
    have e1 : S \ (S ∩ T) = S \ T := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have e2 : T \ (S ∩ T) = B := by
      ext x
      simp only [B, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [e1] at eS
    rw [e2] at eT
    have hp : 0 < ∏ j ∈ S ∩ T, (n+j) := Finset.prod_pos fun j hj => by
      have := (Finset.mem_Icc.mp (hS (Finset.mem_inter.mp hj).1)).1
      omega
    exact Nat.eq_of_mul_eq_mul_right hp (eS.trans (h.trans eT.symm))
  have hd : (n+i : ℤ) ∣ ∏ j ∈ B, (n+j : ℤ) := by
    exact_mod_cast hcancel ▸ Finset.dvd_prod_of_mem (fun j => n+j)
      (Finset.mem_sdiff.mpr ⟨hi, hit⟩)
  have hm : (∏ j ∈ B, (n+j : ℤ)) ≡ ∏ j ∈ B, ((j : ℤ)-i) [ZMOD (n+i : ℤ)] := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert j F hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      apply Int.ModEq.mul _ ih
      apply Int.modEq_iff_dvd.mpr
      rw [show (j : ℤ) - i - (n+j) = -((n : ℤ)+i) by ring]
      exact dvd_neg.mpr (dvd_refl _)
  have hd' : (n+i : ℤ) ∣ ∏ j ∈ B, ((j : ℤ)-i) :=
    Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
  have ha : (n+i) ∣ ∏ j ∈ B, ((j-i)+(i-j)) := by
    have hz : Int.natAbsHom (n+i : ℤ) ∣
        Int.natAbsHom (∏ j ∈ B, ((j : ℤ)-i)) := Int.natAbs_dvd_natAbs.mpr hd'
    rw [map_prod] at hz
    change (n+i : ℤ).natAbs ∣ _ at hz
    rw [← Int.natCast_add, Int.natAbs_natCast] at hz
    convert hz using 1
    apply Finset.prod_congr rfl
    intro j _
    change (j-i)+(i-j) = ((j : ℤ)-i).natAbs
    rcases le_total i j with h | h
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
      omega
    · rw [Int.natAbs_natCast_sub_natCast_of_le h]
      omega
  have hb : ∀ j ∈ B, i ≠ j := fun j hj e => hit (e.symm ▸ (Finset.mem_sdiff.mp hj).1)
  have hp : 0 < ∏ j ∈ B, ((j-i)+(i-j)) :=
    Finset.prod_pos fun j hj => by have := hb j hj; omega
  have hle := (Nat.le_of_dvd hp ha).trans
    (oma_bound d i B hi'.1 hi'.2 (fun j hj => hT (Finset.mem_sdiff.mp hj).1)
      (fun hj => hit (Finset.mem_sdiff.mp hj).1))
  omega

theorem OMA.solution : type_of% @OMA.S_mo_356417_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd n hn S T hS hT h
    exact Finset.Subset.antisymm (oma_subset d n hn S T hS hT h)
      (oma_subset d n hn T S hT hS h.symm)
  · intro d hd m h
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hb : 2*m+3 ≤ d := by dsimp [m]; omega
    let n := m^2+m-1
    have hn : n + 1 = m^2+m := by
      dsimp [n]
      have : 0 < m^2+m := by omega
      omega
    have hs : ({1, 2*m+3} : Finset ℕ) ⊆ Finset.Icc 1 d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have ht : ({m+1, m+2} : Finset ℕ) ⊆ Finset.Icc 1 d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have he := h _ _ hs ht (show (∏ j ∈ ({1, 2*m+3} : Finset ℕ), (n+j)) =
        ∏ j ∈ ({m+1, m+2} : Finset ℕ), (n+j) from by
      rw [Finset.prod_pair (by omega), Finset.prod_pair (by omega)]
      have h1 : n+(2*m+3) = m^2+3*m+2 := by omega
      have h2 : n+(m+1) = m^2+2*m := by omega
      have h3 : n+(m+2) = m^2+2*m+1 := by omega
      rw [hn, h1, h2, h3]
      ring)
    have ho : 1 ∈ ({m+1, m+2} : Finset ℕ) := he ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    omega
  · intro d n S T hS hT h i hi p pp hp
    obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
    have hd := hp.trans (Finset.dvd_prod_of_mem (fun j => n+j) his)
    rw [h, pp.prime.dvd_finset_prod_iff] at hd
    obtain ⟨j, hj, hjp⟩ := hd
    have hi' := Finset.mem_Icc.mp (hS his)
    have hj' := Finset.mem_Icc.mp (hT hj)
    rcases lt_or_gt_of_ne (show j ≠ i from fun e => hit (e ▸ hj)) with hl | hl
    · have hh := Nat.dvd_sub hp hjp
      exact (Nat.le_of_dvd (by omega) hh).trans_lt (by omega)
    · have hh := Nat.dvd_sub hjp hp
      exact (Nat.le_of_dvd (by omega) hh).trans_lt (by omega)
