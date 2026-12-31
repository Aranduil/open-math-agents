import OMAReductions.R_schur_van_der_waerden_number_sw_14_R1

namespace OMA.P_schur_van_der_waerden_number_sw_14_R1_H2

open OMA.S_schur_van_der_waerden_number_sw_14

private def isRed (n : ℕ) : Bool :=
  let r := n % 29
  r == 1 || r == 3 || r == 7 || r == 12 || r == 17 || r == 22 || r == 26 || r == 28

private lemma isRed_mod (n : ℕ) : isRed (n % 29) = isRed n := by
  simp [isRed]

private lemma isRed_sum_free :
    ∀ a b : Fin 29, isRed a.val = true → isRed b.val = true →
      isRed ((a.val + b.val) % 29) = false := by
  decide

private lemma isRed_hits_ap14 :
    ∀ a d : Fin 29, 1 ≤ d.val →
      ∃ i : Fin 14, isRed ((a.val + i.val * d.val) % 29) = true := by
  decide

end OMA.P_schur_van_der_waerden_number_sw_14_R1_H2

theorem OMA.solution : OMA.R_schur_van_der_waerden_number_sw_14_R1.H2 := by
  intro N _hN hF
  by_contra hlt
  have hNle : N ≤ 378 := by omega
  let R : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
    OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed n = true)
  have hRsub : R ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  rcases hF R hRsub with hSchur | hAP
  · rcases hSchur with ⟨x, hx, y, hy, z, hz, hxyz⟩
    have hxR : OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed x = true :=
      (Finset.mem_filter.mp hx).2
    have hyR : OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed y = true :=
      (Finset.mem_filter.mp hy).2
    have hzR : OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed z = true :=
      (Finset.mem_filter.mp hz).2
    let a : Fin 29 := ⟨x % 29, Nat.mod_lt x (by decide)⟩
    let b : Fin 29 := ⟨y % 29, Nat.mod_lt y (by decide)⟩
    have ha : OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed a.val = true := by
      simpa [a, OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed_mod] using hxR
    have hb : OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed b.val = true := by
      simpa [b, OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed_mod] using hyR
    have hfalse := OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed_sum_free a b ha hb
    have hmod : (a.val + b.val) % 29 = z % 29 := by
      dsimp [a, b]
      rw [← Nat.add_mod, hxyz]
    rw [hmod, OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed_mod, hzR] at hfalse
    exact Bool.noConfusion hfalse
  · rcases hAP with ⟨a, d, hd1, hap⟩
    have h0 : a ∈ Finset.Icc 1 N \ R := by simpa using hap 0 (by decide)
    have h13 : a + 13 * d ∈ Finset.Icc 1 N \ R := hap 13 (by decide)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h0).1).1
    have h13le : a + 13 * d ≤ N := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h13).1).2
    have hd29 : d ≤ 29 := by omega
    rcases lt_or_eq_of_le hd29 with hdlt | rfl
    · let a0 : Fin 29 := ⟨a % 29, Nat.mod_lt a (by decide)⟩
      let d0 : Fin 29 := ⟨d, hdlt⟩
      obtain ⟨i, hi⟩ := OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed_hits_ap14 a0 d0 hd1
      have hmem := hap i.val i.isLt
      have hIcc : a + i.val * d ∈ Finset.Icc 1 N := (Finset.mem_sdiff.mp hmem).1
      have hnotR : a + i.val * d ∉ R := (Finset.mem_sdiff.mp hmem).2
      have hmod : (a0.val + i.val * d0.val) % 29 = (a + i.val * d) % 29 := by
        dsimp [a0, d0]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, OMA.P_schur_van_der_waerden_number_sw_14_R1_H2.isRed_mod] at hi
      exact hnotR (Finset.mem_filter.mpr ⟨hIcc, hi⟩)
    · have haeq : a = 1 := by omega
      subst haeq
      have hIcc : 1 ∈ Finset.Icc 1 N := (Finset.mem_sdiff.mp h0).1
      have hnotR : 1 ∉ R := (Finset.mem_sdiff.mp h0).2
      exact hnotR (Finset.mem_filter.mpr ⟨hIcc, by decide⟩)
