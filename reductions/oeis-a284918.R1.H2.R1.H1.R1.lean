import OMAReductions.R_oeis_a284918_R1_H2_R1

-- Reduction oeis-a284918.R1.H2.R1.H1.R1 of step oeis-a284918.R1.H2.R1.H1
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A284918 (Peter Kagey); Lean statement by @max-otc.
-- Uses the midpoint and parity lemmas from the ancestor reduction A284918.R1.

namespace OMA.R_oeis_a284918_R1_H2_R1_H1_R1

open OMA.S_oeis_a284918 OMA.R_oeis_a284918_R1 Finset

/-- Just a scalar count is needed. The certificate does not specify the
two occurrences, their parities, or any unbounded retry witnesses. -/
def H1 : Prop := ∀ (L : List ℕ) (k : ℕ), (good L ∧ ∀ j < L.length, 0 < L.getD j 0 ∧
    ∀ w : ℕ, 0 < w → w < L.getD j 0 → ¬ good (L.take j ++ [w])) →
    2*k ≤ ((range L.length).filter (fun j => L.getD j 0 ≤ k)).card →
    ∀ v : ℕ, 0 < v → v ≤ k → ∀ r : ℕ, r < 2 →
    ∃ m < L.length, m%2 = r ∧ a (m+1) = v ∧ good (seqList m ++ [v])

/-- Open finite computation. The bound comes from a numerical run, which
suggests height 211 gets its second hit at position 25676 (one-based).
No assumption about the sequence beyond this list is made. -/
def H2 : Prop := ∃ L : List ℕ, L.length = 25676 ∧
    (∀ j < L.length, L.getD j 0 ≤ 32290) ∧ (good L ∧ ∀ j < L.length, 0 < L.getD j 0 ∧
    ∀ w : ℕ, 0 < w → w < L.getD j 0 → ¬ good (L.take j ++ [w])) ∧
    600 ≤ ((range L.length).filter (fun j => L.getD j 0 ≤ 300)).card

theorem truncate {L : List ℕ} (h : good L) (n : ℕ) : good (L.take n) := by
  have aux (A B : List ℕ) (g : good (A ++ B)) : good A := by
    intro i j k hi hj hk hij hik hjk he
    apply g i j k (by simp; omega) (by simp; omega) (by simp; omega) hij hik hjk
    simpa only [d, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj,
      List.getD_append _ _ _ _ hk] using he
  exact aux _ (L.drop n) (by simpa using h)

theorem step {L : List ℕ} (h : (good L ∧ ∀ j < L.length, 0 < L.getD j 0 ∧
    ∀ w : ℕ, 0 < w → w < L.getD j 0 → ¬ good (L.take j ++ [w]))) {j : ℕ} (hj : j < L.length) :
    L.take (j+1) = L.take j ++ [L.getD j 0] ∧ good (L.take j ++ [L.getD j 0]) := by
  have e : L.take (j+1) = L.take j ++ [L.getD j 0] := by
    rw [List.take_succ_eq_append_getElem hj]
    simp [List.getD_eq_getElem?_getD, hj]
  exact ⟨e, e ▸ truncate h.1 (j+1)⟩

theorem recover {L : List ℕ} (h : (good L ∧ ∀ j < L.length, 0 < L.getD j 0 ∧
    ∀ w : ℕ, 0 < w → w < L.getD j 0 → ¬ good (L.take j ++ [w]))) {n : ℕ} (hn : n ≤ L.length) :
    seqList n = L.take n := by
  induction n with
  | zero => simp [seqList]
  | succ n ih =>
    have lt : n < L.length := hn
    let S := {w : ℕ | 0 < w ∧ good (L.take n ++ [w])}
    have mem : L.getD n 0 ∈ S := ⟨(h.2 n lt).1, (step h lt).2⟩
    have em : sInf S = L.getD n 0 := by
      refine le_antisymm (Nat.sInf_le mem) ?_
      have hm := Nat.sInf_mem (show S.Nonempty from ⟨_,mem⟩)
      exact le_of_not_gt fun bad => (h.2 n lt).2 _ hm.1 bad hm.2
    rw [seqList, ih lt.le, (step h lt).1]
    exact congrArg (fun w => L.take n ++ [w]) em

theorem value {L : List ℕ} (h : (good L ∧ ∀ j < L.length, 0 < L.getD j 0 ∧
    ∀ w : ℕ, 0 < w → w < L.getD j 0 → ¬ good (L.take j ++ [w]))) {j : ℕ} (hj : j < L.length) :
    a (j+1) = L.getD j 0 := by
  unfold a
  rw [recover h (show j+1 ≤ L.length from hj), Nat.add_one_sub_one]
  simp [List.getD_eq_getElem?_getD, hj]

theorem saturation : H1 := by
  intro L k h hc v hv hkv r hr
  let S := (range L.length).filter fun j => L.getD j 0 ≤ k
  let T := (Icc 1 k) ×ˢ (range 2)
  let f := fun j : ℕ => (L.getD j 0, j%2)
  have idx : ∀ j ∈ S, j < L.length := fun _ hj => mem_range.mp (mem_filter.mp hj).1
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    have e : L.getD i 0 = L.getD j 0 := congrArg Prod.fst eq
    have p : i%2 = j%2 := congrArg Prod.snd eq
    exact parity_injective p ((value h (idx i hi)).trans (e.trans (value h (idx j hj)).symm))
  have sub : S.image f ⊆ T := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(h.2 j (idx j hj)).1, (mem_filter.mp hj).2⟩,
      mem_range.mpr (Nat.mod_lt j (by decide))⟩
  have e : S.image f = T := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_image_of_injOn inj]
    have ht : T.card = 2*k := by simp [T, Nat.card_Icc, Nat.mul_comm]
    rw [ht]
    exact hc
  have hp : (v,r) ∈ S.image f := by
    rw [e]
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hv,hkv⟩, mem_range.mpr hr⟩
  obtain ⟨m,hm,ef⟩ := mem_image.mp hp
  have ev : L.getD m 0 = v := congrArg Prod.fst ef
  have lt := idx m hm
  refine ⟨m, lt, congrArg Prod.snd ef, (value h lt).trans ev, ?_⟩
  rw [recover h lt.le, ← ev]
  exact (step h lt).2

theorem main : H1 → H2 → OMA.R_oeis_a284918_R1_H2_R1.H1 := by
  rintro cover ⟨L,_,_,ok,count⟩ v n hv hv' clear
  obtain ⟨m,_,par,hit,g⟩ := cover L 300 ok count v hv' hv (n%2) (Nat.mod_lt _ (by decide))
  have mn : n ≤ m := by
    by_contra! lt
    obtain ⟨j,hj,hne,e⟩ := midpoint_obstruction lt par hit
    exact clear j hj m lt hne e
  have length_aux (m : ℕ) : (seqList m).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [seqList, ih]
  have len := length_aux m
  have old : good (seqList m) := by
    have z := truncate g (seqList m).length
    rwa [List.take_left] at z
  refine ⟨m,mn,par,?_⟩
  simpa only [len] using (extension_criterion (seqList m) v old).mp g

end OMA.R_oeis_a284918_R1_H2_R1_H1_R1
