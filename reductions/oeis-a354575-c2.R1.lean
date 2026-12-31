import OMAStatements.S_oeis_a354575_c2

-- Reduction oeis-a354575-c2.R1 of A354575: a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared that is coprime to a(n-1) and the difference a
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a354575_c2_R1

open OMA.S_oeis_a354575_c2

-- Adapted from @csjune via LTS Wiki, with the corrected statement namespace.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a354575.R1.H2.R1.lean
theorem term_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

theorem term_next (k : ℕ) : a (k + 2) = OMA.S_oeis_a354575_c2.next (terms k) := by
  rw [term_head (k + 1)]
  rfl

private theorem next_spec (L : List ℕ) (hh : 0 < L.headD 0) :
    let x := OMA.S_oeis_a354575_c2.next L
    0 < x ∧ x ∉ L ∧ x.Coprime (L.headD 0) ∧ (x : ℤ) - L.headD 0 ∉ diffs L := by
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ m.Coprime (L.headD 0) ∧
    (m : ℤ) - L.headD 0 ∉ diffs L}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  obtain ⟨A, hA⟩ := L.toFinset.finite_toSet.bddAbove
  obtain ⟨D, hD⟩ := (diffs L).toFinset.finite_toSet.bddAbove
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (A + L.headD 0 + D.toNat + 1)
  refine ⟨p, hp.pos, ?_, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh (by omega)), ?_⟩
  · intro h
    have := hA (List.mem_toFinset.mpr h)
    omega
  · intro h
    have := hD (List.mem_toFinset.mpr h)
    omega

theorem term_pos (i : ℕ) : 0 < a (i + 1) := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [term_next]
    exact (next_spec _ (term_head i ▸ ih)).1

private theorem mem_history (x k : ℕ) : x ∈ terms k ↔ ∃ i ≤ k, a (i + 1) = x := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← term_next]
    constructor
    · rintro (h | ⟨i, hi, he⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem distinct_of_lt {i j : ℕ} (h : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  have hmem := (mem_history (a (k + 2)) k).mpr ⟨i, by omega, he⟩
  rw [term_next] at hmem
  exact (next_spec _ (term_head k ▸ term_pos k)).2.1 hmem

theorem terms_injective : Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct_of_lt h he).elim
  · exact h
  · exact (distinct_of_lt h he.symm).elim

-- Adapted from @csjune via LTS Wiki, with the corrected statement namespace.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a354575.R1.H2.R1.H1.lean
private theorem diffs_cons (x : ℕ) (L : List ℕ) (h : L ≠ []) :
    diffs (x :: L) = ((x : ℤ) - L.headD 0) :: diffs L := by
  cases L with
  | nil => contradiction
  | cons y ys => rfl

private theorem diff_is_edge {d : ℤ} {n : ℕ} (hd : d ∈ diffs (terms n)) :
    ∃ i < n, d = (a (i + 2) : ℤ) - a (i + 1) := by
  induction n with
  | zero => simp [terms, diffs] at hd
  | succ n ih =>
    have hn : terms n ≠ [] := by cases n <;> simp [terms]
    rw [terms, diffs_cons _ _ hn, List.mem_cons, ← term_next, ← term_head] at hd
    rcases hd with h | h
    · exact ⟨n, by omega, h⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

open Finset hiding diffs

/-- The sum of k distinct positive integers is at least k(k+1)/2. -/
theorem triangular (S : Finset ℕ) (pos : ∀ x ∈ S, 0 < x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨z, hz, hm⟩ := exists_max_image S id h
    have size : S.card ≤ z := by
      have sub : S ⊆ Icc 1 z := fun x hx => mem_Icc.mpr ⟨pos x hx, hm x hx⟩
      simpa [Nat.card_Icc] using card_le_card sub
    have l := ih _ (erase_ssubset hz) (fun x hx => pos x (mem_of_mem_erase hx))
    have he := card_erase_add_one hz
    have hs := sum_erase_add S (fun x => x) hz
    rw [← he] at size ⊢
    nlinarith

/-- A skipped target forces an earlier occurrence of the proposed difference. -/
theorem earlier_edge {m i : ℕ} (hm : 0 < m) (absent : m ∉ terms i)
    (hc : m.Coprime (a (i+1))) (hb : m < a (i+2)) :
    ∃ j < i, a (i+1) + a (j+2) = a (j+1) + m := by
  rw [term_next] at hb
  rw [term_head] at hc
  have hd : (m : ℤ) - (terms i).headD 0 ∈ diffs (terms i) := by
    by_contra hf
    exact hb.not_ge (Nat.sInf_le ⟨hm, absent, hc, hf⟩)
  rw [← term_head] at hd
  obtain ⟨j, hj, e⟩ := diff_is_edge hd
  exact ⟨j, hj, by omega⟩

/-- If k sources must reuse old edges, their distinct old endpoints contribute
at least the triangular sum. The unmatched sources bound the possible surplus. -/
theorem matching_bound {m N M : ℕ} {S : Finset ℕ} (sub : S ⊆ range N)
    (cap : ∀ i < N, a (i+1) ≤ M)
    (pairs : ∀ i ∈ S, ∃ j < N, a (i+1) + a (j+2) = a (j+1) + m) :
    S.card * (S.card + 1) ≤ 2 * ((N - S.card) * M + S.card * m) := by
  classical
  let x (i : ℕ) := a (i+1)
  let y (i : ℕ) := a (i+2)
  have yi : Function.Injective y := by
    intro i j h
    have : i+1 = j+1 := terms_injective h
    omega
  choose! f hf he using pairs
  have fi : Set.InjOn f S := by
    intro i hi j hj e
    have hi' := he i hi
    rw [e] at hi'
    have hj' := he j hj
    apply terms_injective
    dsimp
    omega
  have fs : S.image f ⊆ range N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hf i hi)
  have l := triangular ((S.image f).image y) (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    exact term_pos (j+1))
  rw [card_image_of_injective _ yi, card_image_iff.mpr fi,
    sum_image yi.injOn, sum_image fi] at l
  have eq : (∑ i ∈ S, x i) + (∑ i ∈ S, y (f i)) =
      (∑ i ∈ S.image f, x i) + S.card * m := by
    rw [← sum_add_distrib, sum_image fi, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl he
  have le := sum_le_sum_of_subset_of_nonneg (f := x) fs (fun _ _ _ => Nat.zero_le _)
  have rest := sum_le_card_nsmul (range N \ S) (fun i => x i) M
    (fun i hi => cap i (mem_range.mp (mem_sdiff.mp hi).1))
  rw [card_sdiff_of_subset sub, card_range, smul_eq_mul] at rest
  have total := sum_sdiff (f := x) sub
  omega

/-- Finite sufficient condition, with a bound on the number of incompatible sources. -/
theorem covers {m N M b : ℕ} (hm : 0 < m) (cap : ∀ i < N, a (i+1) ≤ M)
    (few : ((range N).filter fun i => ¬m.Coprime (a (i+1))).card ≤ b)
    (room : 2 * ((b+m) * M + N * m + N * (b+m)) < N * N) :
    m ∈ terms N := by
  by_contra miss
  let S := (range N).filter fun i => m.Coprime (a (i+1)) ∧ m < a (i+2)
  have sub : S ⊆ range N := filter_subset _ _
  have small : ((range N).filter fun i => a (i+2) ≤ m).card ≤ m := by
    have h : Set.InjOn (fun i => a (i+2)) (Set.univ : Set ℕ) := by
      intro i _ j _ e
      have : i+1 = j+1 := terms_injective e
      omega
    have l := card_le_card_of_injOn (s := (range N).filter fun i => a (i+2) ≤ m)
      (t := Icc 1 m) (fun i => a (i+2))
      (fun i hi => mem_Icc.mpr ⟨term_pos (i+1), (mem_filter.mp hi).2⟩)
      (h.mono (Set.subset_univ _))
    simpa [Nat.card_Icc] using l
  have rest : N - S.card ≤ b + m := by
    have c : range N \ S ⊆ ((range N).filter fun i => ¬m.Coprime (a (i+1))) ∪
        ((range N).filter fun i => a (i+2) ≤ m) := by
      intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      by_cases hc : m.Coprime (a (i+1))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, le_of_not_gt (fun h =>
          hn (mem_filter.mpr ⟨hi, hc, h⟩))⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, hc⟩)
    have u := (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add few small))
    rwa [card_sdiff_of_subset sub, card_range] at u
  have h := matching_bound (m := m) sub cap (by
    intro i hi
    obtain ⟨hi, hc, hb⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    have absent : m ∉ terms i := by
      intro hx
      obtain ⟨j, hj, e⟩ := (mem_history m i).mp hx
      exact miss ((mem_history m N).mpr ⟨j, by omega, e⟩)
    obtain ⟨j,hj,e⟩ := earlier_edge hm absent hc hb
    exact ⟨j, by omega, e⟩)
  have sk : S.card ≤ N := by simpa using card_le_card sub
  have gap : N ≤ S.card + (b+m) := by omega
  nlinarith only [h, room, Nat.mul_le_mul_right M rest, Nat.mul_le_mul_right m sk,
    Nat.mul_le_mul_left N gap, Nat.mul_le_mul_left S.card gap,
    Nat.mul_le_mul_right (b+m) sk, Nat.zero_le S.card]

/-- For r distinct factors ≥ 2, the worst ratio is bounded by the telescoping
product over 2, ..., r+1. -/
theorem product_bound (S : Finset ℕ) (two : ∀ p ∈ S, 2 ≤ p) :
    2 ^ S.card ≤ ∏ p ∈ S, p ∧
    (∏ p ∈ S, p) ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨z, hz, hm⟩ := exists_max_image S id h
    have size : S.card + 1 ≤ z := by
      have sub : S ⊆ Icc 2 z := fun x hx => mem_Icc.mpr ⟨two x hx, hm x hx⟩
      have le := card_le_card sub
      rw [Nat.card_Icc] at le
      have := two z hz
      omega
    obtain ⟨lo, hi⟩ := ih _ (erase_ssubset hz) (fun p hp => two p (mem_of_mem_erase hp))
    have he := card_erase_add_one hz
    rw [he] at hi
    rw [← prod_erase_mul _ (fun x => x) hz, ← prod_erase_mul _ (fun x => x-1) hz]
    constructor
    · rw [← he, pow_succ]
      exact Nat.mul_le_mul lo (two z hz)
    · calc
        _ ≤ S.card * (∏ p ∈ S.erase z, (p - 1)) * z := Nat.mul_le_mul_right z hi
        _ = (S.card * z) * ∏ p ∈ S.erase z, (p - 1) := by ring
        _ ≤ ((S.card + 1) * (z-1)) * ∏ p ∈ S.erase z, (p - 1) :=
          Nat.mul_le_mul_right _ (by nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)])
        _ = _ := by ring

theorem totient_lower (x : ℕ) (hx : 0 < x) :
    2 ^ x.primeFactors.card ≤ x ∧ x ≤ (x.primeFactors.card + 1) * x.totient := by
  obtain ⟨lo, hi⟩ := product_bound x.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  refine ⟨lo.trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)), ?_⟩
  have hp : 0 < ∏ p ∈ x.primeFactors, (p-1) :=
    prod_pos (fun p h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt)
  apply le_of_mul_le_mul_right _ hp
  rw [← Nat.totient_mul_prod_primeFactors]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left x.totient hi

theorem coprime_blocks (x k : ℕ) :
    ((Ico 1 (1 + k*x)).filter fun c => x.Coprime c).card = k * x.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico
      (show 1 ≤ 1+k*x by omega) (Nat.le_add_right _ x), filter_union, card_union_of_disjoint,
      ih, Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]
    exact disjoint_left.mpr (fun _ h h' =>
      ((mem_Ico.mp (mem_filter.mp h).1).2).not_ge (mem_Ico.mp (mem_filter.mp h').1).1)

theorem history_lengths (n : ℕ) :
    (terms n).length = n+1 ∧ (diffs (terms n)).length = n := by
  induction n with
  | zero => simp [terms, diffs]
  | succ n ih =>
    have hn : terms n ≠ [] := by cases n <;> simp [terms]
    rw [terms, diffs_cons _ _ hn, List.length_cons, List.length_cons, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Every smaller positive coprime is either visited or blocked by an old gap. -/
theorem greedy_cap (n k : ℕ) (hk : k * a (n+1) ≤ a (n+2)) :
    k * (a (n+1)).totient ≤ 2 * (n+1) := by
  let S := (Ico 1 (1 + k * a (n+1))).filter fun c => (a (n+1)).Coprime c
  let B := (diffs (terms n)).toFinset.image (fun d => (d + (a (n+1) : ℤ)).toNat)
  have sub : S ⊆ insert (a (n+2)) ((terms n).toFinset ∪ B) := by
    intro c hc
    obtain ⟨hi, hc⟩ := mem_filter.mp hc
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hi
    by_cases h : c = a (n+2)
    · exact mem_insert.mpr (Or.inl h)
    apply mem_insert_of_mem
    by_cases old : c ∈ terms n
    · exact mem_union_left _ (List.mem_toFinset.mpr old)
    have prev : (c : ℤ) - a (n+1) ∈ diffs (terms n) := by
      by_contra fresh
      have lt : c < a (n+2) := by omega
      rw [term_next] at lt
      rw [term_head] at hc fresh
      exact lt.not_ge (Nat.sInf_le ⟨hpos, old, hc.symm, fresh⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_, List.mem_toFinset.mpr prev, by simp⟩)
  have sc : S.card = k * (a (n+1)).totient := coprime_blocks _ _
  have total := (card_le_card sub).trans (card_insert_le _ _)
  have bc : B.card ≤ n := card_image_le.trans
    ((List.toFinset_card_le _).trans_eq (history_lengths n).2)
  have cc := (card_union_le (terms n).toFinset B).trans
    (Nat.add_le_add ((List.toFinset_card_le _).trans_eq (history_lengths n).1) bc)
  omega

theorem scale_bound {u r : ℕ} (hu : 8 ≤ u)
    (h : 2^r ≤ 4 * (4^u * 4^u) * (r+1)) : r+1 ≤ 5*u := by
  have base : 4 * (5*u+1) < 2^u := by
    clear h
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [pow_succ]
      omega
  have aux : ∀ j ≥ 5*u, 4 * (4^u * 4^u) * (j+1) < 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have eq : 2 ^ (5*u) = 4^u * 4^u * 2^u := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        rfl
      rw [eq]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        Nat.mul_lt_mul_of_pos_left base (show 0 < 4^u * 4^u by positivity)
    | succ j hj ih =>
      rw [pow_succ]
      nlinarith only [ih, Nat.zero_le (4 * (4^u * 4^u) * j)]
  exact Nat.succ_le_of_lt (lt_of_not_ge fun ge => h.not_gt (aux r ge))

/-- An explicit upper bound on all terms through index 16^u + 1. -/
theorem walk_bound (u : ℕ) (hu : 8 ≤ u) :
    ∀ i ≤ 4^u * 4^u, a (i+1) ≤ 20*u * (4^u * 4^u) := by
  let N := 4^u * 4^u
  have pos : 0 < N := by unfold N; positivity
  intro i
  induction i with
  | zero =>
    intro _
    have ha : a 1 = 1 := rfl
    rw [ha]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ i ih =>
    intro hi
    by_cases small : a (i+2) ≤ a (i+1)
    · exact small.trans (ih (by omega))
    let x := a (i+1)
    let y := a (i+2)
    let k := y / x
    let r := x.primeFactors.card
    have xp : 0 < x := term_pos i
    have xy : x < y := lt_of_not_ge small
    have hk : 0 < k := Nat.div_pos xy.le xp
    have yk : y ≤ 2 * (k*x) := by
      have z : y < (k+1)*x := (Nat.div_lt_iff_lt_mul xp).mp (Nat.lt_succ_self k)
      nlinarith [Nat.mul_le_mul_right x hk]
    have kc : k * x.totient ≤ 2 * N :=
      (greedy_cap i k (Nat.div_mul_le_self y x)).trans (Nat.mul_le_mul_left 2 hi)
    obtain ⟨lower, rat⟩ := totient_lower x xp
    have yc : y ≤ 4 * N * (r+1) := calc
      y ≤ 2 * (k*x) := yk
      _ ≤ 2 * (k*((r+1)*x.totient)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k rat)
      _ = 2 * (k*x.totient) * (r+1) := by ring
      _ ≤ 2 * (2*N) * (r+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ kc)
      _ = _ := by ring
    have rc := scale_bound (r := r) hu (lower.trans (xy.le.trans yc))
    exact (yc.trans (Nat.mul_le_mul_left _ rc)).trans_eq
      (show 4 * N * (5*u) = 20*u*N by ring)

theorem polynomial_bound (u : ℕ) (hu : 8 ≤ u) : 900*u*u < 4^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ]
    nlinarith

theorem enough_room {u m b : ℕ} (hu : 8 ≤ u) (hm : m ≤ 4 * 4^u)
    (hb : 900*u*u*b ≤ 20*u*(4^u * 4^u)) :
    let N := 4^u * 4^u
    2 * ((b+m) * (20*u*N) + N*m + N*(b+m)) < N*N := by
  let N := 4^u * 4^u
  let D := 900*u*u
  have hp : 0 < N := by unfold N; positivity
  have small : D*m ≤ 4*N := calc
    D*m ≤ 4^u*(4*4^u) := Nat.mul_le_mul (polynomial_bound u hu).le hm
    _ = _ := by unfold N; ring
  have bnd : D*(b+m) ≤ (20*u+4)*N := by
    rw [mul_add, add_mul]
    exact Nat.add_le_add hb small
  have num : 2*((20*u+4)*(20*u)+4+(20*u+4)) < D := by
    unfold D
    nlinarith
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
  change D*(2*((b+m)*(20*u*N)+N*m+N*(b+m))) < D*(N*N)
  calc
    _ = 2 * (D*(b+m)*(20*u*N) + N*(D*m) + N*(D*(b+m))) := by ring
    _ ≤ 2 * ((20*u+4)*N*(20*u*N) + N*(4*N) + N*((20*u+4)*N)) := by gcongr
    _ = 2*((20*u+4)*(20*u)+4+(20*u+4)) * (N*N) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right num (by positivity)

/-- Incompatibility on this scale has to be frequent to cause an omission. -/
theorem coverage_by_frequency {u m : ℕ} (hu : 8 ≤ u) (pos : 0 < m) (hm : m ≤ 4 * 4^u)
    (few : 900*u*u*((range (4^u * 4^u)).filter fun i =>
      ¬m.Coprime (a (i+1))).card ≤ 20*u*(4^u * 4^u)) :
    m ∈ terms (4^u * 4^u) :=
  covers pos (fun i hi => walk_bound u hu i hi.le) le_rfl (enough_room hu hm few)

/-- At scale u a single common obstruction of size ≥ 900u² cannot prevent a visit. -/
theorem single_factor {u m p : ℕ} (hu : 8 ≤ u) (pos : 0 < m) (hm : m ≤ 4 * 4^u)
    (hp : 900*u*u ≤ p) (bad : ∀ x, ¬m.Coprime x → p ∣ x) :
    m ∈ terms (4^u * 4^u) := by
  let N := 4^u * 4^u
  let M := 20*u*N
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp
  let S := (range N).filter fun i => ¬m.Coprime (a (i+1))
  have mul : ∀ i ∈ S, a (i+1) / p * p = a (i+1) :=
    fun i hi => Nat.div_mul_cancel (bad _ (mem_filter.mp hi).2)
  have c : S.card ≤ M / p := by
    have l := card_le_card_of_injOn (s := S) (t := Icc 1 (M / p))
      (fun i => a (i+1) / p) (by
        intro i hi
        obtain ⟨h,hc⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (term_pos i) (bad _ hc)) pp,
          Nat.div_le_div_right (walk_bound u hu i (mem_range.mp h).le)⟩)
      (by
        intro i hi j hj he
        apply terms_injective
        exact (mul i hi).symm.trans ((congrArg (· * p) he).trans (mul j hj)))
    simpa [Nat.card_Icc] using l
  apply coverage_by_frequency hu pos hm
  exact (Nat.mul_le_mul hp c).trans (Nat.mul_div_le M p)

/-- Every prime above the explicit cutoff occurs by term p²+1. -/
theorem large_prime (p : ℕ) (hp : p.Prime) (big : 65536 ≤ p) :
    ∃ i ≤ p*p, a (i+1) = p := by
  let u := Nat.log 4 p
  have hu : 8 ≤ u := Nat.le_log_of_pow_le (by decide : 1 < 4) big
  have low : 4^u ≤ p := Nat.pow_log_le_self 4 hp.ne_zero
  have high : p ≤ 4 * 4^u := by
    rw [mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 4) p).le
  have h := single_factor (p := p) hu hp.pos high ((polynomial_bound u hu).le.trans low)
    (fun x h => Classical.byContradiction fun hn => h (hp.coprime_iff_not_dvd.mpr hn))
  obtain ⟨i, hi, e⟩ := (mem_history _ _).mp h
  exact ⟨i, hi.trans (Nat.mul_le_mul low low), e⟩

/-- Missing m forces every sufficiently large prime p to be preceded by a
fall of exactly p - m. The occurrence has a uniform quadratic deadline. -/
theorem shifted_prime_falls (m : ℕ) (hm : 0 < m) (miss : ∀ i, a (i+1) ≠ m) :
    ∃ B : ℕ, ∀ p ≥ B, Nat.Prime p →
      ∃ i ≤ p*p, a (i+1) = p ∧ ∃ j < i, p + a (j+2) = a (j+1) + m := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ i ≥ T, m < a (i+1) :=
    Filter.eventually_atTop.mp (terms_injective.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))
  let A := (range T).sup fun i => a (i+1)
  refine ⟨65536 + m + A, ?_⟩
  intro p hb hp
  obtain ⟨i, hi, e⟩ := large_prime p hp (by omega)
  have late : T ≤ i := by
    by_contra! h
    have ha : a (i+1) ≤ A := le_sup (f := fun j => a (j+1)) (mem_range.mpr h)
    omega
  have free : m ∉ terms i := by
    intro h
    obtain ⟨j, _, he⟩ := (mem_history _ _).mp h
    exact miss j he
  have hc : m.Coprime (a (i+1)) := by
    rw [e]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
  obtain ⟨j,hj,eq⟩ := earlier_edge hm free hc (hT (i+1) (by omega))
  exact ⟨i, hi, e, j, hj, by omega⟩

/-- Arbitrarily large primes have no occurrence after the first 3p/4 steps.
The occurrence itself is supplied unconditionally by large_prime. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p ≥ B, Nat.Prime p ∧ ∀ i : ℕ, a (i+1) = p → 4*i ≤ 3*p

/-- Falls grow at most as 5/4 times the step index, up to a constant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ j : ℕ, 4*a (j+1) ≤ 4*a (j+2) + 5*j + C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354575_c2.main := by
  intro early slow
  obtain ⟨C,hC⟩ := slow
  refine ⟨?_, ?_, ?_⟩
  · rintro (_|n) hn
    · exact False.elim (Nat.not_succ_le_zero 0 hn)
    exact term_pos n
  · rintro (_|i) hi (_|j) hj h
    · exact False.elim (Nat.not_succ_le_zero 0 hi)
    · exact False.elim (Nat.not_succ_le_zero 0 hi)
    · exact False.elim (Nat.not_succ_le_zero 0 hj)
    exact congrArg Nat.succ (terms_injective h)
  · intro m hm
    by_contra absent
    have miss : ∀ i, a (i+1) ≠ m := fun i h =>
      absent ⟨i+1, Nat.succ_pos i, h⟩
    obtain ⟨B,hB⟩ := shifted_prime_falls m hm miss
    obtain ⟨p,hp,prime,fast⟩ := early (B + 16*m + 4*C + 1)
    obtain ⟨i,_,e,j,hj,eq⟩ := hB p (by omega) prime
    have := fast i e
    have := hC j
    omega

end OMA.R_oeis_a354575_c2_R1
