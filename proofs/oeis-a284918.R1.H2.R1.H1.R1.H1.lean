import OMAReductions.R_oeis_a284918_R1_H2_R1_H1_R1

-- Credit: @ordinarybob
-- Source: https://oeis.org/A284918

namespace OMA.P_oeis_a284918_R1_H2_R1_H1_R1_H1

open OMA.S_oeis_a284918 Finset

private lemma good_take {L : List ℕ} (hg : good L) (n : ℕ) : good (L.take n) := by
  intro i j k hi hj hk hij hik hjk heq
  have hiL : i < L.length := by rw [List.length_take] at hi; omega
  have hjL : j < L.length := by rw [List.length_take] at hj; omega
  have hkL : k < L.length := by rw [List.length_take] at hk; omega
  have hin : i < n := by rw [List.length_take] at hi; omega
  have hjn : j < n := by rw [List.length_take] at hj; omega
  have hkn : k < n := by rw [List.length_take] at hk; omega
  have hgi : (L.take n).getD i 0 = L.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hin]
  have hgj : (L.take n).getD j 0 = L.getD j 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjn]
  have hgk : (L.take n).getD k 0 = L.getD k 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkn]
  apply hg i j k hiL hjL hkL hij hik hjk
  simpa only [d, hgi, hgj, hgk] using heq

private lemma take_succ_eq {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    L.take (j + 1) = L.take j ++ [L.getD j 0] := by
  rw [List.take_succ_eq_append_getElem hj]
  simp [List.getD_eq_getElem?_getD, hj]

private lemma seqList_eq_take {L : List ℕ}
    (hL : good L ∧ ∀ j < L.length, 0 < L.getD j 0 ∧
      ∀ w : ℕ, 0 < w → w < L.getD j 0 → ¬ good (L.take j ++ [w])) :
    ∀ n ≤ L.length, seqList n = L.take n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hle
    have hlt : n < L.length := hle
    have htake : L.take (n + 1) = L.take n ++ [L.getD n 0] := take_succ_eq hlt
    have hgood_next : good (L.take n ++ [L.getD n 0]) := by
      rw [← htake]
      exact good_take hL.1 (n + 1)
    have hmem : L.getD n 0 ∈ {m : ℕ | 0 < m ∧ good (L.take n ++ [m])} :=
      ⟨(hL.2 n hlt).1, hgood_next⟩
    have hsInf : sInf {m : ℕ | 0 < m ∧ good (L.take n ++ [m])} = L.getD n 0 := by
      apply le_antisymm (Nat.sInf_le hmem)
      by_contra hlt_s
      push Not at hlt_s
      have hne : ({m : ℕ | 0 < m ∧ good (L.take n ++ [m])}).Nonempty := ⟨_, hmem⟩
      have hsm := Nat.sInf_mem hne
      exact (hL.2 n hlt).2 _ hsm.1 hlt_s hsm.2
    rw [seqList, ih (Nat.le_of_lt hlt), hsInf, htake]

private lemma same_parity_eq_aux {L : List ℕ} (hg : good L) {i j : ℕ}
    (hij : i < j) (hj : j < L.length) (hpar : i % 2 = j % 2) (hval : L.getD i 0 = L.getD j 0) :
    False := by
  let c : ℕ := (i + j) / 2
  have hic : i < c := by omega
  have hcj : c < j := by omega
  have hcL : c < L.length := by omega
  have hiL : i < L.length := by omega
  have hdiff : ((c : ℤ) - (i : ℤ)) ^ 2 = ((c : ℤ) - (j : ℤ)) ^ 2 := by
    have hsum : (c : ℤ) - (i : ℤ) = -((c : ℤ) - (j : ℤ)) := by omega
    rw [hsum, neg_sq]
  apply hg c i j hcL hiL hj (by omega) (by omega) (by omega)
  unfold d
  rw [hdiff, hval]

private lemma same_parity_eq {L : List ℕ} (hg : good L) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hpar : i % 2 = j % 2)
    (hval : L.getD i 0 = L.getD j 0) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (same_parity_eq_aux hg hlt hj hpar hval)
  · exact heq
  · exact False.elim (same_parity_eq_aux hg hgt hi hpar.symm hval.symm)

private theorem main_proof : OMA.R_oeis_a284918_R1_H2_R1_H1_R1.H1 := by
  intro L k hL hcard v hv hvk r hr
  let S : Finset ℕ := (range L.length).filter (fun j => L.getD j 0 ≤ k)
  let T : Finset (ℕ × ℕ) := (Icc 1 k) ×ˢ (range 2)
  let phi : ℕ → ℕ × ℕ := fun j => (L.getD j 0, j % 2)
  have hmaps : ∀ j ∈ S, phi j ∈ T := by
    intro j hj
    have hjr : j < L.length := mem_range.mp (mem_filter.mp hj).1
    have hjk : L.getD j 0 ≤ k := (mem_filter.mp hj).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(hL.2 j hjr).1, hjk⟩, mem_range.mpr (Nat.mod_lt j (by decide))⟩
  have hinj : Set.InjOn phi (S : Set ℕ) := by
    intro i hi j hj heq
    have hiL : i < L.length := mem_range.mp (mem_filter.mp hi).1
    have hjL : j < L.length := mem_range.mp (mem_filter.mp hj).1
    exact same_parity_eq hL.1 hiL hjL (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  have hTcard : T.card = 2 * k := by
    simp [T, Nat.card_Icc, mul_comm]
  have himg_sub : S.image phi ⊆ T := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact hmaps j hj
  have himg_eq : S.image phi = T := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injOn hinj, hTcard]
    exact hcard
  have hvr : (v, r) ∈ S.image phi := by
    rw [himg_eq]
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hv, hvk⟩, mem_range.mpr hr⟩
  obtain ⟨m, hmS, hmphi⟩ := mem_image.mp hvr
  have hmL : m < L.length := mem_range.mp (mem_filter.mp hmS).1
  have hmval : L.getD m 0 = v := congrArg Prod.fst hmphi
  have hmpar : m % 2 = r := congrArg Prod.snd hmphi
  have ha_eq : a (m + 1) = v := by
    unfold a
    rw [seqList_eq_take hL (m + 1) hmL, Nat.add_one_sub_one, ← hmval]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self m)]
  have hgood_ext : good (seqList m ++ [v]) := by
    rw [seqList_eq_take hL m (Nat.le_of_lt hmL), ← hmval, ← take_succ_eq hmL]
    exact good_take hL.1 (m + 1)
  exact ⟨m, hmL, hmpar, ha_eq, hgood_ext⟩

end OMA.P_oeis_a284918_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a284918_R1_H2_R1_H1_R1.H1 :=
  OMA.P_oeis_a284918_R1_H2_R1_H1_R1_H1.main_proof
