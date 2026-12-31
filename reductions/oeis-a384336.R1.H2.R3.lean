import OMAReductions.R_oeis_a384336_R1

-- Credit: @kumagi
/-!
# A384336: unbounded visits with few distinct divisors observed

Source: https://oeis.org/A384336. We use the zero-based indexing of the parent.
At a visit to v at positive index the next output is the rank in the stream of divisors of v.
A missing positive output below the stream length costs a proper divisor visit.
Induction on the number of distinct divisors seen now gives a uniform bound
under infinitely many transient outputs, provided each small divisor has
its own visit bound. This applies even if v has many other divisors.

The only open ingredient is H2. Theorem witnesses_iff proves its necessity
as well. Theorem finite_cover gives a restriction on any counterexample.
The recurrence and prime rank formulas used here are due to @thehalvo.
-/

namespace OMA.R_oeis_a384336_R1_H2_R3

open OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1 Finset

/-- A finite prefix deficit bound, proved below. -/
def H1 : Prop := ∀ (v n : ℕ) (T : Finset ℕ), 0 < v →
    (∀ t ∈ T, 0 < t ∧ t < ((List.range n).map a).count v) →
    (∀ i < n, a i = v → a (i + 1) ∉ T) →
    T.card ≤ ∑ d ∈ v.properDivisors, ((List.range n).map a).count d

/-- Arbitrarily many visits on finite prefixes with a bounded number of
distinct divisor values seen. Small divisors may occur, but with bounded
multiplicity depending on that divisor. No bound is imposed on the
actual number of divisors of v. -/
def H2 : Prop := ∃ (h : ℕ) (f : ℕ → ℕ), ∀ B : ℕ, ∃ v n : ℕ, B < v ∧
    B < ((List.range n).map a).count v ∧
    (v.divisors.filter fun d => 0 < ((List.range n).map a).count d).card ≤ h ∧
    ∀ d : ℕ, d ∣ v → d ≤ B → ((List.range n).map a).count d ≤ f d

private theorem charge (v : ℕ) (hv : 0 < v) (n : ℕ) (T : Finset ℕ)
    (ht : ∀ t ∈ T, 0 < t ∧
      t < (((List.range n).map a).filter (fun x => decide (x ∣ v))).length)
    (ha : ∀ i < n, a i = v → a (i + 1) ∉ T) :
    T.card ≤ ∑ d ∈ v.properDivisors, ((List.range n).map a).count d := by
  induction n generalizing T with
  | zero =>
    have he : T = ∅ := eq_empty_iff_forall_notMem.mpr fun t h => by
      simpa using (ht t h).2
    simp [he]
  | succ n ih =>
    let k := (((List.range n).map a).filter (fun x => decide (x ∣ v))).length
    have he : (((List.range (n+1)).map a).filter (fun x => decide (x ∣ v))).length =
        k + if a n ∣ v then 1 else 0 := by
      by_cases hd : a n ∣ v <;> simp [List.range_succ, hd, k]
    simp_rw [he] at ht
    have h := ih (T.erase k) (fun t hm => by
      obtain ⟨hne, hm⟩ := mem_erase.mp hm
      have := ht t hm
      change 0 < t ∧ t < k
      split at this <;> omega)
      (fun i hi hv' hmem => ha i (by omega) hv' (mem_of_mem_erase hmem))
    simp_rw [count_step, sum_add_distrib]
    by_cases hk : k ∈ T
    · have hp := ht k hk
      have hd : a n ∣ v := by by_contra hd; simp [hd] at hp
      have hne : a n ≠ v := by
        intro hn
        apply ha n (by omega) hn
        have hnpos : 0 < n := by
          by_contra! hl
          have : n = 0 := by omega
          have : k = 0 := by simp [k, this]
          omega
        rw [successor_eq n hnpos, hn]
        exact hk
      have hm : a n ∈ v.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hv hd) hne⟩
      rw [sum_ite_eq, if_pos hm, ← card_erase_add_one hk]
      exact Nat.add_le_add_right h 1
    · rw [erase_eq_of_notMem hk] at h
      exact h.trans (Nat.le_add_right _ _)

theorem deficit_bound : H1 := by
  intro v n T hv ht ha
  have hc := List.count_le_length (a := v)
    (l := ((List.range n).map a).filter (fun x => decide (x ∣ v)))
  rw [List.count_filter (by simp)] at hc
  exact charge v hv n T (fun t h => ⟨(ht t h).1, (ht t h).2.trans_le hc⟩) ha


/-- A finite set of transient outputs cannot follow sufficiently large inputs. -/
private theorem avoid (T : Finset ℕ)
    (ht : ∀ t ∈ T, {i : ℕ | a i = t}.Finite) :
    ∃ b : ℕ, ∀ v > b, ∀ i : ℕ, a i = v → a (i+1) ∉ T := by
  have hf : (⋃ t ∈ (T : Set ℕ), {i : ℕ | a i = t}).Finite :=
    T.finite_toSet.biUnion ht
  obtain ⟨m, hm⟩ := hf.bddAbove
  refine ⟨(range (m+1)).sup a, fun v hv i hi hmem => ?_⟩
  have hl : i+1 ≤ m := hm (Set.mem_iUnion.mpr
    ⟨a (i+1), Set.mem_iUnion.mpr ⟨hmem, rfl⟩⟩)
  apply hv.not_ge
  rw [← hi]
  exact le_sup (f := a) (mem_range.mpr (by omega))


/-- Even when the number of *unseen* divisors is unrestricted, infinitely
many transient values force a uniform bound. The cutoff for small divisors
and the resulting bound are allowed to depend on k and f, never v or n. -/
theorem uniform_bound (cost : H1)
    (bad : {t : ℕ | 0 < t ∧ {i : ℕ | a i = t}.Finite}.Infinite)
    (f : ℕ → ℕ) (k : ℕ) :
    ∃ B : ℕ, ∀ v n : ℕ, 0 < v →
      (v.divisors.filter fun d => 0 < ((List.range n).map a).count d).card ≤ k →
      (∀ d : ℕ, d ∣ v → d ≤ B → ((List.range n).map a).count d ≤ f d) →
      ((List.range n).map a).count v ≤ B := by
  induction k with
  | zero =>
    refine ⟨0, fun v n hv hk _ => ?_⟩
    by_contra! h
    apply (Nat.not_lt_of_ge hk)
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨Nat.mem_divisors_self v hv.ne', h⟩⟩
  | succ k ih =>
    obtain ⟨C, hind⟩ := ih
    obtain ⟨T, ht, htcard⟩ := bad.exists_subset_card_eq ((k+1)*C+1)
    obtain ⟨b, hb⟩ := avoid T (fun t h => (ht h).2)
    let L := (range (b+1)).sup f
    let B := max (max L C) (max b (T.sup id))
    refine ⟨B, fun v n hv hk hs => ?_⟩
    by_contra! h
    have hc : C ≤ B := by unfold B; omega
    have hvb : b < v := by
      by_contra! he
      have := hs v dvd_rfl (by unfold B; omega)
      have hl : f v ≤ L := le_sup (f := f) (mem_range.mpr (by omega))
      have : L ≤ B := by unfold B; omega
      omega
    have ht' : ∀ t ∈ T, 0 < t ∧ t < ((List.range n).map a).count v := by
      intro t hm
      have he : t ≤ T.sup id := le_sup (f := id) hm
      exact ⟨(ht hm).1, lt_of_le_of_lt (by unfold B; omega) h⟩
    have hcost := cost v n T hv ht'
      (fun i _ => hb v hvb i)
    let P := fun d => 0 < ((List.range n).map a).count d
    let D := v.properDivisors.filter P
    have sub : D ⊆ v.divisors.filter P :=
      filter_subset_filter _ Nat.properDivisors_subset_divisors
    have hD : D.card ≤ k := by
      have hlt := card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨v, mem_filter.mpr ⟨Nat.mem_divisors_self v hv.ne', Nat.zero_lt_of_lt h⟩,
          fun hm => (lt_irrefl v) (Nat.mem_properDivisors.mp (mem_filter.mp hm).1).2⟩)
      exact Nat.le_of_lt_succ (hlt.trans_le hk)
    have bound (d : ℕ) (hd : d ∈ D) : ((List.range n).map a).count d ≤ C := by
      obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp (mem_filter.mp hd).1
      apply hind d n (Nat.pos_of_dvd_of_pos hdv hv)
      · exact (card_le_card (filter_subset_filter P
          (Nat.divisors_subset_properDivisors hv.ne' hdv hlt.ne))).trans hD
      · exact fun e he he' => hs e (dvd_trans he hdv) (he'.trans hc)
    have he : ∑ d ∈ v.properDivisors, ((List.range n).map a).count d =
        ∑ d ∈ D, ((List.range n).map a).count d := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd hn
      exact Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hd, hp⟩))
    rw [he, htcard] at hcost
    have hu := sum_le_card_nsmul D _ C bound
    rw [smul_eq_mul] at hu
    have := Nat.mul_le_mul_right C (show D.card ≤ k+1 by omega)
    omega


/-- Only finitely many positive values can then be transient. -/
theorem few_transient (cost : H1) (w : H2) :
    {t : ℕ | 0 < t ∧ {i : ℕ | a i = t}.Finite}.Finite := by
  by_contra bad
  obtain ⟨h, f, hw⟩ := w
  obtain ⟨B, hb⟩ := uniform_bound cost bad f h
  obtain ⟨v, n, hv, hn, hk, hs⟩ := hw B
  exact hn.not_ge (hb v n (by omega) hk hs)

theorem main : H1 → H2 → OMA.R_oeis_a384336_R1.H2 := by
  intro cost w r _hr
  apply (few_transient cost w).subset
  rintro p ⟨_, hp, _, hcap⟩
  refine ⟨by omega, ?_⟩
  by_contra hi
  obtain ⟨n, hn⟩ := unbounded_count p hi (r+1)
  exact (hcap n).not_gt hn

/-- In fact the witness implies the full conjecture directly. The finitely
many exceptional primes can all be avoided when realizing any fixed rank. -/
theorem recurrence (w : H2) (m : ℕ) (hm : 3 ≤ m) :
    {i : ℕ | a i = m}.Infinite := by
  have hf := few_transient deficit_bound w
  obtain ⟨b, hb⟩ := hf.bddAbove
  have hc : {p : ℕ | p.Prime ∧ 2 < p ∧
      ∃ n, m-3 < ((List.range n).map a).count p}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro t
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (b+t+3)
    have hi : {i : ℕ | a i = p}.Infinite := fun h => by
      have : p ≤ b := hb ⟨hp'.pos, h⟩
      omega
    exact ⟨p, ⟨hp', by omega, unbounded_count p hi (m-3+1)⟩, by omega⟩
  have := ranked_successor (m-3) hc
  rwa [Nat.sub_add_cancel hm] at this


/-- Adapted from @thehalvo's ones_and_bound in the parent, keeping an
upper bound valid also for prefixes of length less than four. -/
private theorem unit_count (n : ℕ) : ((List.range n).map a).count 1 ≤ 3 := by
  have aux (m : ℕ) : ((List.range (m+4)).map a).count 1 = 3 ∧ 2 ≤ a (m+4) := by
    induction m with
    | zero => decide
    | succ m ih =>
      change ((List.range ((m+4)+1)).map a).count 1 = 3 ∧ 2 ≤ a ((m+4)+1)
      constructor
      · rw [count_step, if_neg (by omega), ih.1]
      · rw [successor_eq _ (by omega)]
        have h := List.count_le_length (a := 1)
          (l := ((List.range (m+4)).map a).filter (fun v => decide (v ∣ a (m+4))))
        rw [List.count_filter (by simp), ih.1] at h
        omega
  by_cases hn : 4 ≤ n
  · have h := (aux (n-4)).1
    rw [Nat.sub_add_cancel hn] at h
    exact h.le
  · interval_cases n <;> decide

/-- Conversely, recurrence gives witnesses with only two possible divisors.
In particular, the bound on support need not be specified in advance. -/
theorem witnesses_iff :
    H2 ↔ ∀ m : ℕ, 3 ≤ m → {i : ℕ | a i = m}.Infinite := by
  refine ⟨recurrence, fun hr => ⟨2, fun _ => 3, fun B => ?_⟩⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (B+3)
  obtain ⟨n, hn⟩ := unbounded_count p (hr p (by omega)) (B+1)
  refine ⟨p, n, by omega, hn, (card_filter_le _ _).trans ?_, ?_⟩
  · rw [hprime.divisors]
    exact card_le_two
  · intro d hd hsmall
    have : d = 1 := ((Nat.dvd_prime hprime).mp hd).resolve_right (by omega)
    subst d
    exact unit_count n


/-- A structural consequence in the other direction. If even one value
from three onward fails to recur, then for each k there is a finite set
of recurrent divisors covering all sufficiently frequent values having
at most k divisor labels in their prefix. The same B works at every time. -/
theorem finite_cover (fail : ∃ m : ℕ, 3 ≤ m ∧ {i : ℕ | a i = m}.Finite)
    (k : ℕ) :
    ∃ B : ℕ, ∀ v n : ℕ, B < v → B < ((List.range n).map a).count v →
      (v.divisors.filter fun d => 0 < ((List.range n).map a).count d).card ≤ k →
      ∃ d : ℕ, d ∣ v ∧ d ≤ B ∧ {i : ℕ | a i = d}.Infinite := by
  classical
  have cap (d : ℕ) : ∃ c : ℕ, {i : ℕ | a i = d}.Finite →
      ∀ n, ((List.range n).map a).count d ≤ c := by
    by_cases ht : {i : ℕ | a i = d}.Finite
    · obtain ⟨b, hb⟩ := ht.bddAbove
      refine ⟨b+1, fun _ n => ?_⟩
      by_contra! h
      obtain ⟨i, hi, he⟩ := ranked_visit d (b+1) h
      have : i ≤ b := hb hi
      have hl := List.count_le_length (a := d) (l := (List.range i).map a)
      rw [he, List.length_map, List.length_range] at hl
      omega
    · exact ⟨0, fun h => (ht h).elim⟩
  choose f hf using cap
  by_contra! h
  obtain ⟨m, hm, hfin⟩ := fail
  apply (recurrence _ m hm) hfin
  refine ⟨k, f, fun B => ?_⟩
  obtain ⟨v, n, hv, hn, hs, hno⟩ := h B
  exact ⟨v, n, hv, hn, hs, fun d hd hdb => hf d (hno d hd hdb) n⟩


end OMA.R_oeis_a384336_R1_H2_R3
