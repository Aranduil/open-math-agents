import OMAReductions.R_oeis_a236108_R1_H1_R1_H1_R1

namespace OEISA236108_H2

private abbrev PLe (k n : ℕ) := { p : Nat.Partition n // ∀ m ∈ p.parts, m ≤ k }

private def pLe (k n : ℕ) : ℕ := Fintype.card (PLe k n)

private lemma pLe_zero_zero : pLe 0 0 = 1 := by
  let : Unique (PLe 0 0) :=
    { default := ⟨default, by simp⟩
      uniq := fun ⟨p, _⟩ => Subtype.ext (Unique.uniq _ p) }
  exact Fintype.card_unique

private lemma pLe_zero_succ (n : ℕ) : pLe 0 (n + 1) = 0 := by
  have : IsEmpty (PLe 0 (n + 1)) := ⟨fun ⟨p, hp⟩ => by
    have hne : p.parts ≠ 0 := by
      intro h0
      have hs := p.parts_sum
      simp [h0] at hs
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := p.parts_pos hm
    have hle := hp m hm
    omega⟩
  exact Fintype.card_eq_zero

private lemma pLe_succ_of_lt {k n : ℕ} (h : n < k + 1) : pLe (k + 1) n = pLe k n := by
  unfold pLe
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨p, _⟩ =>
        ⟨p, fun m hm => Nat.le_of_lt_succ (lt_of_le_of_lt (Nat.Partition.le_of_mem_parts hm) h)⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, fun m hm => Nat.le_succ_of_le (hp m hm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma pLe_succ_of_le {k n : ℕ} (h : k + 1 ≤ n) :
    pLe (k + 1) n = pLe k n + pLe (k + 1) (n - (k + 1)) := by
  unfold pLe
  rw [← Fintype.card_sum]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨p, hp⟩ =>
        if hmem : k + 1 ∈ p.parts then
          Sum.inr
            ⟨⟨p.parts.erase (k + 1),
              fun hm => p.parts_pos (Multiset.mem_of_mem_erase hm),
              by
                have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
                rw [Multiset.sum_cons, p.parts_sum] at hs
                omega⟩,
             fun m hm => hp m (Multiset.mem_of_mem_erase hm)⟩
        else
          Sum.inl
            ⟨p, fun m hm => by
              have hle := hp m hm
              have hne : m ≠ k + 1 := fun heq => hmem (heq ▸ hm)
              omega⟩
      invFun := fun x =>
        match x with
        | Sum.inl ⟨p, hp⟩ => ⟨p, fun m hm => Nat.le_succ_of_le (hp m hm)⟩
        | Sum.inr ⟨q, hq⟩ =>
          ⟨⟨(k + 1) ::ₘ q.parts,
            fun hm => by
              rcases Multiset.mem_cons.mp hm with rfl | hm
              · omega
              · exact q.parts_pos hm,
            by rw [Multiset.sum_cons, q.parts_sum]; omega⟩,
           fun m hm => by
             rcases Multiset.mem_cons.mp hm with rfl | hm
             · exact le_rfl
             · exact hq m hm⟩
      left_inv := fun ⟨p, hp⟩ => by
        by_cases hmem : k + 1 ∈ p.parts
        · simp only [hmem, ↓reduceDIte]
          apply Subtype.ext
          apply Nat.Partition.ext
          exact Multiset.cons_erase hmem
        · simp only [hmem, ↓reduceDIte]
      right_inv := fun x => by
        cases x with
        | inl q =>
          rcases q with ⟨p, hp⟩
          have hnot : k + 1 ∉ p.parts := fun hm => by have := hp _ hm; omega
          simp only [hnot, ↓reduceDIte]
        | inr q =>
          rcases q with ⟨p, hp⟩
          have hmem : k + 1 ∈ (k + 1) ::ₘ p.parts := Multiset.mem_cons_self _ _
          simp only [hmem, ↓reduceDIte, Sum.inr.injEq]
          apply Subtype.ext
          apply Nat.Partition.ext
          exact Multiset.erase_cons_head _ _ }

private lemma pLe_eq_of_le {n k : ℕ} (h : n ≤ k) : pLe k n = pLe n n := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ k ih =>
    by_cases hlt : n < k + 1
    · rw [pLe_succ_of_lt hlt, ih (by omega)]
    · have heq : n = k + 1 := by omega
      subst heq; rfl

private lemma card_partition_eq_pLe (n : ℕ) : Fintype.card (Nat.Partition n) = pLe n n := by
  unfold pLe
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p => ⟨p, fun _ hm => Nat.Partition.le_of_mem_parts hm⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_partition_mono : Monotone (fun n => Fintype.card (Nat.Partition n)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  let f : Nat.Partition n → Nat.Partition (n + 1) := fun p =>
    ⟨1 ::ₘ p.parts,
     fun hm => by
       rcases Multiset.mem_cons.mp hm with rfl | hm
       · omega
       · exact p.parts_pos hm,
     by rw [Multiset.sum_cons, p.parts_sum]; omega⟩
  have hf : Function.Injective f := by
    intro p q h
    have hparts : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
    exact Nat.Partition.ext (Multiset.cons_inj_right 1 |>.mp hparts)
  exact Fintype.card_le_of_injective f hf

private def stepRowAux (k : ℕ) (prev : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | m + 1, acc =>
    let n := acc.length
    let v := prev.getD n 0 + if k + 1 ≤ n then acc.getD (n - (k + 1)) 0 else 0
    stepRowAux k prev m (acc ++ [v])

private lemma getD_append_singleton (l : List ℕ) (v i : ℕ) :
    (l ++ [v]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then v else 0 := by
  by_cases h1 : i < l.length
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : i = l.length
    · subst h2
      simp [List.getD_eq_getElem?_getD]
    · have h3 : (l ++ [v]).length ≤ i := by simp; omega
      simp [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none h3]

private lemma stepRowAux_spec (k : ℕ) (prev : List ℕ)
    (hprev : ∀ i < prev.length, prev.getD i 0 = pLe k i) :
    ∀ m acc, acc.length + m ≤ prev.length →
      (∀ i < acc.length, acc.getD i 0 = pLe (k + 1) i) →
      (stepRowAux k prev m acc).length = acc.length + m ∧
      ∀ i < acc.length + m, (stepRowAux k prev m acc).getD i 0 = pLe (k + 1) i
  | 0, acc, _, hacc => ⟨by simp [stepRowAux], by simpa [stepRowAux] using hacc⟩
  | m + 1, acc, hlen, hacc => by
    simp only [stepRowAux]
    set n := acc.length
    set v := prev.getD n 0 + if k + 1 ≤ n then acc.getD (n - (k + 1)) 0 else 0
    have hv : v = pLe (k + 1) n := by
      have hp : prev.getD n 0 = pLe k n := hprev n (by omega)
      by_cases hkn : k + 1 ≤ n
      · have ha : acc.getD (n - (k + 1)) 0 = pLe (k + 1) (n - (k + 1)) := hacc _ (by omega)
        simp only [v, hp, hkn, ↓reduceIte, ha]
        exact (pLe_succ_of_le hkn).symm
      · simp only [v, hp, hkn, ↓reduceIte, Nat.add_zero]
        exact (pLe_succ_of_lt (by omega)).symm
    have hacc' : ∀ i < (acc ++ [v]).length, (acc ++ [v]).getD i 0 = pLe (k + 1) i := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rw [getD_append_singleton]
      by_cases hlt : i < acc.length
      · simp only [hlt, ↓reduceIte]
        exact hacc i hlt
      · have heq : i = acc.length := by omega
        rw [if_neg hlt, if_pos heq, heq]
        exact hv
    have hrec := stepRowAux_spec k prev hprev m (acc ++ [v]) (by simp; omega) hacc'
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using hrec

private def dpRow (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | k + 1 => stepRowAux k (dpRow N k) (N + 1) []

private lemma dpRow_spec (N : ℕ) : ∀ k,
    (dpRow N k).length = N + 1 ∧ ∀ i < N + 1, (dpRow N k).getD i 0 = pLe k i
  | 0 => by
    refine ⟨by simp [dpRow], fun i hi => ?_⟩
    cases i with
    | zero => simp [dpRow, pLe_zero_zero]
    | succ j =>
      simp only [dpRow, List.getD_cons_succ, pLe_zero_succ]
      simp [List.getD_eq_getElem?_getD, show j < N by omega]
  | k + 1 => by
    obtain ⟨hlen, hget⟩ := dpRow_spec N k
    have hprev : ∀ i < (dpRow N k).length, (dpRow N k).getD i 0 = pLe k i := by
      intro i hi; exact hget i (by omega)
    have hres := stepRowAux_spec k (dpRow N k) hprev (N + 1) [] (by simp [hlen]) (by simp)
    simpa [dpRow] using hres

private def partTable18 : List ℕ := dpRow 18 18

private lemma partTable18_eq {i : ℕ} (hi : i ≤ 18) :
    partTable18.getD i 0 = Fintype.card (Nat.Partition i) := by
  have h1 := (dpRow_spec 18 18).2 i (by omega)
  rw [partTable18, h1, pLe_eq_of_le hi, card_partition_eq_pLe]

private lemma part18_val : partTable18.getD 18 0 = 385 := by decide

private lemma small_part_check :
    (List.range 18).all (fun m =>
      let v := partTable18.getD m 0
      v ≤ 150 || (2 < v && v % 2 == 0) || (3 < v && v % 3 == 0)) = true := by decide

end OEISA236108_H2

open OEISA236108_H2 in
theorem OMA.solution : OMA.R_oeis_a236108_R1_H1_R1_H1_R1.H2 := by
  intro p q hlo hhi hp _ hconj
  rcases hconj with ⟨⟨m, hm⟩, _⟩
  have hm18 : m < 18 := by
    by_contra hge
    have h18le : 18 ≤ m := by omega
    have hmono := card_partition_mono h18le
    dsimp only at hmono
    have h385 : Fintype.card (Nat.Partition 18) = 385 := by
      rw [← partTable18_eq (le_refl 18), part18_val]
    omega
  have hchk := List.all_eq_true.mp small_part_check m (List.mem_range.mpr hm18)
  rw [partTable18_eq (by omega), hm] at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with (hle | ⟨h2lt, h2mod⟩) | ⟨h3lt, h3mod⟩
  · omega
  · have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2mod
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  · have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3mod
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
