import OMAReductions.R_oeis_a236108_R1_H1_R1_H2_R1

-- Reduction oeis-a236108.R1.H1.R1.H2.R1.H2.R1 of step oeis-a236108.R1.H1.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a236108_R1_H1_R1_H2_R1_H2_R1

open Finset Nat.Partition OMA.S_oeis_a236108

-- The recurrence and monotonicity are adapted from @remuonageru.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374976
private lemma monotonic : Monotone (fun n => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Fintype.card_congr
    (partitionWithPartEquiv (a := 1) (n := n+1) le_rfl (by omega))
  exact h.symm.le.trans (Fintype.card_subtype_le _)


-- The only prime candidate above 600 below index 77 is 17977,
-- whose square is strictly between P(104) and P(105).
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private lemma start_index (i j p : ℕ) (hp : p.Prime) (hb : 600 < p)
    (hi : Fintype.card (Nat.Partition i) = p)
    (hj : Fintype.card (Nat.Partition j) = p*p) :
    77 ≤ i ∧ 10619863 ≤ p := by
  let small (a n : ℕ) := restricted n (fun i => i ≤ a)

  have mem_small {a n : ℕ} {p : Nat.Partition n} :
      p ∈ small a n ↔ ∀ i ∈ p.parts, i ≤ a := by
    simp [small, restricted]

  have full (a n : ℕ) (h : n ≤ a) :
      (small a n).card = Fintype.card (Nat.Partition n) := by
    have eq : small a n = univ := by
      exact eq_univ_of_forall fun p => mem_small.mpr fun _ hi => (le_of_mem_parts hi).trans h
    rw [eq, card_univ]

  have empty_bound (n : ℕ) : (small 0 n).card = if n = 0 then 1 else 0 := by
    by_cases h : n = 0
    · subst n
      rw [full 0 0 le_rfl, Fintype.card_unique, if_pos rfl]
    · have eq : small 0 n = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro p hp
        have z : p.parts = 0 := by
          apply Multiset.eq_zero_of_forall_notMem
          intro i hi
          exact (p.parts_pos hi).not_ge (mem_small.mp hp i hi)
        exact h (by simpa [z] using p.parts_sum.symm)
      rw [eq, card_empty, if_neg h]

  /- Partitions using the largest allowed part correspond to partitions of
  the remainder by removing one copy of that part. -/
  have remove_part (a n : ℕ) (ha : 0 < a) (h : a ≤ n) :
      ((small a n).filter fun p => a ∈ p.parts).card = (small a (n-a)).card := by
    let e := partitionWithPartEquiv ha h
    refine card_bij' (fun p hp => e ⟨p,(mem_filter.mp hp).2⟩)
      (fun q _ => (e.symm q).val) ?_ ?_ ?_ ?_
    · intro p hp
      apply mem_small.mpr
      intro i hi
      change i ∈ p.parts.erase a at hi
      exact mem_small.mp (mem_filter.mp hp).1 i (p.parts.erase_subset a hi)
    · intro q hq
      refine mem_filter.mpr ⟨mem_small.mpr ?_, (e.symm q).property⟩
      intro i hi
      change i ∈ a ::ₘ q.parts at hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · exact mem_small.mp hq i hi
    · intro p hp
      exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (mem_filter.mp hp).2⟩)
    · intro q _
      exact e.apply_symm_apply q

  have recurrence (a n : ℕ) :
      (small (a+1) n).card = (small a n).card +
        if a+1 ≤ n then (small (a+1) (n-(a+1))).card else 0 := by
    have without : ((small (a+1) n).filter fun p => a+1 ∉ p.parts) = small a n := by
      ext p
      rw [mem_filter, mem_small, mem_small]
      constructor
      · rintro ⟨hall,hn⟩ i hi
        have hne : i ≠ a+1 := by rintro rfl; exact hn hi
        have := hall i hi
        omega
      · intro hall
        exact ⟨fun i hi => (hall i hi).trans (by omega), fun h => (Nat.lt_succ_self a).not_ge (hall _ h)⟩
    rw [← card_filter_add_card_filter_not (s := small (a+1) n) (fun p => a+1 ∈ p.parts),
      without, Nat.add_comm]
    split
    · next h => rw [remove_part _ _ (by omega) h]
    · next h =>
        have eq : ((small (a+1) n).filter fun p => a+1 ∈ p.parts) = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr fun p hp =>
            h (le_of_mem_parts (mem_filter.mp hp).2)
        rw [eq, card_empty]

  -- Base 10^9 digits encode a row. Both the base case and every cell
  -- of the recurrence are checked, so no assumption on carries is needed.
  let row : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) 1 (fun a prev =>
      prev * ((1000000000^((a+1)*106)-1) / (1000000000^(a+1)-1)) % 1000000000^106)
  let value (m n : ℕ) := row m / 1000000000^n % 1000000000
  have initial : ∀ n : Fin 106, value 0 n.val = if n.val = 0 then 1 else 0 := by
    unfold value row
    decide +kernel
  have step : ∀ a : Fin 105, ∀ n : Fin 106,
      value (a.val+1) n.val = value a.val n.val +
        if a.val+1 ≤ n.val then value (a.val+1) (n.val-(a.val+1)) else 0 := by
    unfold value row
    decide +kernel
  have correct (s : ℕ) : ∀ a n : ℕ, a+n = s → a ≤ 105 → n ≤ 105 →
      (small a n).card = value a n := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a n heq ha hn
      cases a with
      | zero =>
        rw [empty_bound]
        exact (initial ⟨n, by omega⟩).symm
      | succ a =>
        have eq : value (a+1) n = value a n +
            if a+1 ≤ n then value (a+1) (n-(a+1)) else 0 :=
          step ⟨a, by omega⟩ ⟨n, by omega⟩
        rw [recurrence, eq, ih (a+n) (by omega) a n rfl (by omega) hn]
        split
        · rw [ih (a+1+(n-(a+1))) (by omega) (a+1) (n-(a+1)) rfl ha (by omega)]
        · rfl

  have certified (n : ℕ) (hn : n ≤ 105) :
      Fintype.card (Nat.Partition n) = value 105 n :=
    (full 105 n hn).symm.trans (correct (105+n) 105 n rfl le_rfl hn)


  -- A candidate proper factor of each composite count.
  let factor (n : ℕ) := ([1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 2, 2, 7, 1, 3, 2, 3, 3, 5, 2, 3, 2, 2, 5, 3, 2, 2, 2, 2, 5, 2, 2, 3, 3, 2, 3, 1, 7, 5, 3, 2, 3, 2, 3, 5, 2, 2, 2, 3, 5, 2, 3, 3, 3, 5, 2, 11, 2, 2, 2, 17, 3, 2, 3, 2, 2, 2, 1181, 3, 5, 2, 3, 11, 23, 2, 2, 7] : List ℕ).getD n 1

  have fact : ∀ n : Fin 77, value 105 n.val ≤ 600 ∨ value 105 n.val = 17977 ∨
      (1 < factor n.val ∧ factor n.val < value 105 n.val ∧ factor n.val ∣ value 105 n.val) := by
    unfold factor value row
    decide +kernel
  have bounds : value 105 104 < 17977*17977 ∧ 17977*17977 < value 105 105 := by
    unfold value row
    decide +kernel
  have base : value 105 77 = 10619863 := by
    unfold value row
    decide +kernel
  have h : 77 ≤ i := by
    by_contra! lt
    have f := fact ⟨i,lt⟩
    change value 105 i ≤ 600 ∨ value 105 i = 17977 ∨
      (1 < factor i ∧ factor i < value 105 i ∧ factor i ∣ value 105 i) at f
    rw [← certified i (by omega), hi] at f
    rcases f with f | f | ⟨u,v,w⟩
    · omega
    · rw [f] at hj
      rcases le_or_gt j 104 with l | l
      · have ge : Fintype.card (Nat.Partition j) ≤ Fintype.card (Nat.Partition 104) := monotonic l
        rw [hj, certified 104 (by decide)] at ge
        exact bounds.1.not_ge ge
      · have ge : Fintype.card (Nat.Partition 105) ≤ Fintype.card (Nat.Partition j) := monotonic l
        rw [hj, certified 105 le_rfl] at ge
        exact bounds.2.not_ge ge
    · rcases (Nat.dvd_prime hp).mp w with he | he <;> omega
  have ge : Fintype.card (Nat.Partition 77) ≤ Fintype.card (Nat.Partition i) := monotonic h
  rw [hi, certified 77 (by decide), base] at ge
  exact ⟨h,ge⟩

/-- Encode a pair by even parts and odd parts. For k parts on the odd side
we add only k−1 ones, saving one unit while keeping k recoverable. -/
private lemma square_bound (i : ℕ) (hi : 0 < i) :
    Fintype.card (Nat.Partition i) * Fintype.card (Nat.Partition i) <
      Fintype.card (Nat.Partition (4*i-1)) := by
  let ev (x : ℕ) := 2*x
  let od (x : ℕ) := 2*x-1
  have nonempty (p : Nat.Partition i) : 0 < p.parts.card := by
    by_contra! h
    have h0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  have se (s : Multiset ℕ) : (s.map ev).sum = 2*s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, ev, mul_add]
  have so (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
      (s.map od).sum + s.card = 2*s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (by simp)
      have h := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      unfold od at *
      omega
  let tail (q : Nat.Partition i) :=
    q.parts.map od + Multiset.replicate (q.parts.card-1) 1
  let encode (pq : Nat.Partition i × Nat.Partition i) : Nat.Partition (4*i-1) :=
    { parts := pq.1.parts.map ev + tail pq.2
      parts_pos := by
        intro a ha
        unfold tail at ha
        rcases Multiset.mem_add.mp ha with h | h
        · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
          have := pq.1.parts_pos hx
          unfold ev
          omega
        · rcases Multiset.mem_add.mp h with h | h
          · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
            have := pq.2.parts_pos hx
            unfold od
            omega
          · rw [(Multiset.mem_replicate.mp h).2]
            decide
      parts_sum := by
        unfold tail
        rw [Multiset.sum_add, se, pq.1.parts_sum, Multiset.sum_add, Multiset.sum_replicate,
          smul_eq_mul, mul_one]
        have h := so pq.2.parts (fun _ hx => pq.2.parts_pos hx)
        rw [pq.2.parts_sum] at h
        have := nonempty pq.2
        omega }
  have recover (p q : Nat.Partition i) :
      (encode (p,q)).parts.filter (fun n => n%2 = 0) = p.parts.map ev := by
    change (p.parts.map ev + tail q).filter _ = _
    rw [Multiset.filter_add]
    have he : (p.parts.map ev).filter (fun n => n%2 = 0) = p.parts.map ev := by
      apply Multiset.filter_eq_self.mpr
      intro a ha
      obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp ha
      unfold ev
      omega
    have ho : (tail q).filter (fun n => n%2 = 0) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro a ha
      unfold tail at ha
      rcases Multiset.mem_add.mp ha with h | h
      · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
        have := q.parts_pos hx
        unfold od
        omega
      · rw [(Multiset.mem_replicate.mp h).2]
        decide
    rw [he, ho, add_zero]
  have inj : Function.Injective encode := by
    rintro ⟨p,q⟩ ⟨r,s⟩ h
    have he : p.parts.map ev = r.parts.map ev := by
      rw [← recover p q, h, recover]
    have hp : p = r := Nat.Partition.ext (Multiset.map_injective
      (show Function.Injective ev by unfold ev; intro x y h; dsimp only at h; omega) he)
    subst r
    have hm := congrArg Nat.Partition.parts h
    change p.parts.map ev + tail q = p.parts.map ev + tail s at hm
    have ht := add_left_cancel hm
    unfold tail at ht
    have hc := congrArg Multiset.card ht
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate] at hc
    have hcard : q.parts.card = s.parts.card := by omega
    rw [hcard] at ht
    have hq : q = s := Nat.Partition.ext (Multiset.map_injective
      (show Function.Injective od by unfold od; intro x y h; dsimp only at h; omega) (add_right_cancel ht))
    rw [hq]
  have miss : ¬ Function.Surjective encode := by
    intro h
    obtain ⟨⟨p,q⟩,he⟩ := h (Nat.Partition.indiscrete (4*i-1))
    have hc := congrArg (fun z => z.parts.card) he
    simp only [encode, tail, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      Nat.Partition.indiscrete_parts (by omega : 4*i-1 ≠ 0), Multiset.card_singleton] at hc
    have := nonempty p
    have := nonempty q
    omega
  rw [← Fintype.card_prod]
  exact Fintype.card_lt_of_injective_not_surjective encode inj miss

/-- Lower part of the possible index interval. -/
def H1 : Prop :=
  ∀ i j p : ℕ, 77 ≤ i → i < j → j ≤ 3*i → 10619863 ≤ p → p.Prime →
    Fintype.card (Nat.Partition i) = p → Fintype.card (Nat.Partition j) ≠ p*p

/-- Upper part of the possible index interval. -/
def H2 : Prop :=
  ∀ i j p : ℕ, 77 ≤ i → 3*i < j → j < 4*i-1 → 10619863 ≤ p → p.Prime →
    Fintype.card (Nat.Partition i) = p → Fintype.card (Nat.Partition j) ≠ p*p

-- Taking q = p in the original obstruction shows that the square case
-- alone is necessary as well as sufficient.
theorem main : H1 → H2 → OMA.R_oeis_a236108_R1_H1_R1_H2_R1.H2 := by
  rintro h1 h2 p q hb hp _ ⟨⟨i,hi⟩, _, ⟨j,hj⟩, _⟩
  obtain ⟨hi',hp'⟩ := start_index i j p hp hb hi hj
  have lt : i < j := by
    by_contra! le
    have h : Fintype.card (Nat.Partition j) ≤ Fintype.card (Nat.Partition i) := monotonic le
    rw [hj, hi] at h
    exact (Nat.lt_mul_self_iff.mpr hp.one_lt).not_ge h
  have ub : j < 4*i-1 := by
    by_contra! le
    have h : Fintype.card (Nat.Partition (4*i-1)) ≤ Fintype.card (Nat.Partition j) := monotonic le
    have v := square_bound i (by omega)
    rw [hi] at v
    rw [hj] at h
    exact v.not_ge h
  rcases le_or_gt j (3*i) with l | l
  · exact h1 i j p hi' lt l hp' hp hi hj
  · exact h2 i j p hi' l ub hp' hp hi hj

end OMA.R_oeis_a236108_R1_H1_R1_H2_R1_H2_R1
