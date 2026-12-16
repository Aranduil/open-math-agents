import OMAReductions.R_oeis_a257112_R1

-- Reduction oeis-a257112.R1.H1.R1 of step oeis-a257112.R1.H1
-- Credit: @HoganV

/-!
# Local obstructions to extending the coprime spiral

Source: https://oeis.org/A257112, especially the exclusion of 10 at position 12.
Compare the factorial-divisor test for the related A255370 in
`reductions/oeis-a255370.R1.H1.R1.lean`.

At a positive prefix, only the prime divisors of the occupied cells matter.
Each axial distance-two cell demands one prime absent from the immediate
neighbors. Each knight cell greater than one must have at least one of its
primes omitted. The other direction of strict connection, distinctness and
all reservations can be handled at once by adjoining one new large prime.

The exchange lemma `peel` gives a local obstruction to satisfying these
demands. In a minimal blocking family of knights, *every* prime p of every
member k must have a witness demand. It has no other option in k, and
every alternative belongs to some family member not containing p. Otherwise
we could drop p, adding all alternatives that only affect knights which
already lose p. Thus the two remaining questions concern single empty
demands and the occurrence of such interlocking families along the spiral.
-/

namespace OMA.R_oeis_a257112_R1_H1_R1

open OMA.S_oeis_a257112
open OMA.R_oeis_a257112_R1 (tab_length lt_of_initVal)

/-- Every occupied cell two axial steps away has a prime unavailable
to all immediate neighbors. Only prefixes before a first failure matter. -/
def H1 : Prop :=
  ∀ n : ℕ, initVal n = 0 → 0 ∉ tab n →
    let v := val (tab n)
    let occ := fun j => j < n ∨ initVal j ≠ 0
    let d := fun j => pos j - pos n
    let free := fun p : ℕ => ∀ i, occ i → (d i).1.natAbs + (d i).2.natAbs = 1 →
      p ∉ (v i).primeFactors
    ∀ j, occ j →
      ((d j).1.natAbs = 2 ∧ (d j).2 = 0) ∨ ((d j).1 = 0 ∧ (d j).2.natAbs = 2) →
      ∃ p ∈ (v j).primeFactors, free p

/-- Every nonempty family of knight cells admits an exchange. Some prime
`p` of a member `k` can be replaced in each affected demand by another
prime of `k`, or by a prime whose incidence in this family is dominated
by that of `p`. The replacement can be different for different demands. -/
def H2 : Prop :=
  ∀ n : ℕ, initVal n = 0 → 0 ∉ tab n →
    let v := val (tab n)
    let occ := fun j => j < n ∨ initVal j ≠ 0
    let d := fun j => pos j - pos n
    let free := fun p : ℕ => ∀ i, occ i → (d i).1.natAbs + (d i).2.natAbs = 1 →
      p ∉ (v i).primeFactors
    let D := fun j p => p ∈ (v j).primeFactors ∧ free p
    ∀ U : Finset ℕ, U.Nonempty →
      (∀ i ∈ U, occ i ∧ 1 < v i ∧
        (((d i).1.natAbs = 1 ∧ (d i).2.natAbs = 2) ∨
         ((d i).1.natAbs = 2 ∧ (d i).2.natAbs = 1))) →
      ∃ k ∈ U, ∃ p ∈ (v k).primeFactors, ∀ j, occ j →
        ((d j).1.natAbs = 2 ∧ (d j).2 = 0) ∨ ((d j).1 = 0 ∧ (d j).2.natAbs = 2) →
        D j p → ∃ q, D j q ∧ q ≠ p ∧
          (q ∈ (v k).primeFactors ∨ ∀ i ∈ U, q ∈ (v i).primeFactors → p ∈ (v i).primeFactors)

/-- `D j` is the set of options for demand `j`, `K i` a forbidden set.
The selected set `S` must meet each demand but contain no forbidden set. -/
lemma peel (need knight : ℕ → Prop) (D K : ℕ → ℕ → Prop)
    (available : ∀ j, need j → ∃ p, D j p)
    (exchange : ∀ U : Finset ℕ, U.Nonempty → (∀ i ∈ U, knight i) →
      ∃ k ∈ U, ∃ p, K k p ∧ ∀ j, need j → D j p →
        ∃ q, D j q ∧ q ≠ p ∧ (K k q ∨ ∀ i ∈ U, K i q → K i p))
    (U : Finset ℕ) (hu : ∀ i ∈ U, knight i) :
    ∃ S : ℕ → Prop, (∀ j, need j → ∃ p, D j p ∧ S p) ∧
      ∀ i ∈ U, ∃ p, K i p ∧ ¬ S p := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · obtain ⟨k, hk, p, hkp, reroute⟩ := exchange U ne hu
      obtain ⟨S, meets, avoids⟩ := ih (U.erase k) (Finset.erase_ssubset hk)
        (fun i hi => hu i (Finset.mem_erase.mp hi).2)
      by_cases full : ∀ q, K k q → S q
      · -- Remove p. We can add any q supported only on knights losing p.
        refine ⟨fun q => q ≠ p ∧ (S q ∨ ∀ i ∈ U, K i q → K i p), ?_, ?_⟩
        · intro j hj
          obtain ⟨r, hr, sr⟩ := meets j hj
          by_cases e : r = p
          · obtain ⟨q, hq, hne, good⟩ := reroute j hj (e ▸ hr)
            exact ⟨q, hq, hne, good.imp_left (full q)⟩
          · exact ⟨r, hr, e, .inl sr⟩
        · intro i hi
          by_cases hit : K i p
          · exact ⟨p, hit, fun h => h.1 rfl⟩
          have hne : i ≠ k := by rintro rfl; exact hit hkp
          obtain ⟨q, hq, miss⟩ := avoids i (Finset.mem_erase.mpr ⟨hne, hi⟩)
          exact ⟨q, hq, fun h => h.2.elim miss (fun g => hit (g i hi hq))⟩
      · refine ⟨S, meets, ?_⟩
        intro i hi
        by_cases e : i = k
        · subst i
          push Not at full
          exact full
        · exact avoids i (Finset.mem_erase.mpr ⟨e, hi⟩)
    · refine ⟨fun _ => True, ?_, fun i hi => (ne ⟨i, hi⟩).elim⟩
      intro j hj
      obtain ⟨p, hp⟩ := available j hj
      exact ⟨p, hp, trivial⟩

/-- Realize an arbitrary pattern on primes up to `B`, with a new prime
ensuring that no earlier support can contain the new one. -/
lemma realize (B : ℕ) (P : ℕ → Prop) :
    ∃ m > B, ∀ y ≤ B, (¬ m.primeFactors ⊆ y.primeFactors) ∧
      ∀ p ∈ y.primeFactors, p ∈ m.primeFactors ↔ P p := by
  classical
  obtain ⟨r, hr, prime⟩ := Nat.exists_infinite_primes (B+1)
  let F := insert r ((Finset.range (B+1)).filter (fun p => p.Prime ∧ P p))
  have primes : ∀ p ∈ F, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hf
    · exact prime
    · exact (Finset.mem_filter.mp hf).2.1
  let m := ∏ p ∈ F, p
  have supp : m.primeFactors = F := Nat.primeFactors_prod primes
  have rm : r ∈ m.primeFactors := supp.symm ▸ Finset.mem_insert_self _ _
  refine ⟨m, lt_of_lt_of_le hr (Nat.le_of_mem_primeFactors rm), ?_⟩
  intro y hy
  refine ⟨fun sub => (not_lt.mpr ((Nat.le_of_mem_primeFactors (sub rm)).trans hy)) hr, ?_⟩
  intro p hp
  have le := (Nat.le_of_mem_primeFactors hp).trans hy
  have pr := Nat.prime_of_mem_primeFactors hp
  have diff : p ≠ r := by omega
  simp [supp, F, diff, Nat.lt_succ_of_le le, pr]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/oeis-a255370.R1.H1.R1.lean#L168-L170 (via LTS Wiki)
private theorem seed_bound (j : ℕ) : initVal j ≤ 9 := by
  unfold initVal
  split_ifs <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/oeis-a255370.R1.H1.R1.lean#L172-L178 (via LTS Wiki)
lemma occupied_bounds {L : List ℕ} (hz : 0 ∉ L) {j : ℕ}
    (hj : j < L.length ∨ initVal j ≠ 0) :
    val L j ≠ 0 ∧ val L j ≤ L.sum + 9 := by
  by_cases h : j < L.length
  · have eq : val L j = L[j] := by simp [val, h, List.getD_eq_getElem?_getD]
    rw [eq]
    have mem := List.getElem_mem (l := L) h
    exact ⟨fun e => hz (e ▸ mem), (List.le_sum_of_mem mem).trans (by omega)⟩
  · rw [val, if_neg h]
    exact ⟨hj.resolve_left h, (seed_bound j).trans (by omega)⟩

/-- Exact local criterion, valid even for lists not generated by the spiral.
Only the values of `P` on the finitely many old primes are tested. -/
lemma support_iff (L : List ℕ) (hz : 0 ∉ L) :
    {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j, initVal j ≠ m) ∧ Ok L m}.Nonempty ↔
    ∃ P : ℕ → Prop, ∀ j : ℕ, j ≠ L.length → (j < L.length ∨ initVal j ≠ 0) →
      let d := pos j - pos L.length
      let F := (val L j).primeFactors
      (d.1.natAbs + d.2.natAbs = 1 → ∀ p ∈ F, ¬ P p) ∧
      ((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) → ∃ p ∈ F, P p) ∧
      ((d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1) →
        1 < val L j → ∃ p ∈ F, ¬ P p) := by
  constructor
  · rintro ⟨m, hm, _, reserved, ok⟩
    have h1 : 1 < m := by
      have : 1 ≠ m := reserved 0
      omega
    refine ⟨fun p => p ∈ m.primeFactors, ?_⟩
    intro j hj occ
    obtain ⟨near, far, jump⟩ := ok j hj occ
    have nz := (occupied_bounds hz occ).1
    refine ⟨fun h p hp hpm => Finset.disjoint_left.mp
      (near h).disjoint_primeFactors hpm hp, ?_, ?_⟩
    · intro h
      obtain ⟨p, hpm, hp⟩ := Finset.not_disjoint_iff.mp
        (fun hd => far h ((Nat.disjoint_primeFactors hm.ne' nz).mp hd))
      exact ⟨p, hp, hpm⟩
    · intro h old
      exact Finset.not_subset.mp (fun sub => jump h ⟨h1, old, .inr sub⟩)
  · rintro ⟨P, legal⟩
    obtain ⟨m, hm, pattern⟩ := realize (L.sum + 9) P
    refine ⟨m, by omega, fun h => ?_, fun j => ?_, ?_⟩
    · have := List.le_sum_of_mem h
      omega
    · have := seed_bound j
      omega
    intro j hj occ
    obtain ⟨near, far, jump⟩ := legal j hj occ
    obtain ⟨nz, le⟩ := occupied_bounds hz occ
    obtain ⟨newp, test⟩ := pattern _ le
    refine ⟨?_, ?_, ?_⟩
    · intro h
      refine (Nat.disjoint_primeFactors (by omega : m ≠ 0) nz).mp
        (Finset.disjoint_left.mpr ?_)
      exact fun p hpm hp => near h p hp ((test p hp).mp hpm)
    · intro h cop
      obtain ⟨p, hp, use⟩ := far h
      exact Finset.disjoint_left.mp cop.disjoint_primeFactors ((test p hp).mpr use) hp
    · rintro h ⟨_, old, sub | sub⟩
      · exact newp sub
      · obtain ⟨p, hp, miss⟩ := jump h old
        exact miss ((test p hp).mp (sub hp))

lemma continue_at (h1 : H1) (h2 : H2) (n : ℕ) (hn : initVal n = 0) (hz : 0 ∉ tab n) :
    {m : ℕ | 0 < m ∧ m ∉ tab n ∧ (∀ j, initVal j ≠ m) ∧ Ok (tab n) m}.Nonempty := by
  classical
  let v := val (tab n)
  let occ := fun j => j < n ∨ initVal j ≠ 0
  let d := fun j => pos j - pos n
  let free := fun p : ℕ => ∀ i, occ i → (d i).1.natAbs + (d i).2.natAbs = 1 →
    p ∉ (v i).primeFactors
  let need := fun j => occ j ∧
    (((d j).1.natAbs = 2 ∧ (d j).2 = 0) ∨ ((d j).1 = 0 ∧ (d j).2.natAbs = 2))
  let knight := fun i => occ i ∧ 1 < v i ∧
    (((d i).1.natAbs = 1 ∧ (d i).2.natAbs = 2) ∨ ((d i).1.natAbs = 2 ∧ (d i).2.natAbs = 1))
  let K := fun i (p : ℕ) => p ∈ (v i).primeFactors
  let D := fun j p => K j p ∧ free p
  let U := (Finset.range (n+23)).filter knight
  have mem : ∀ i, knight i → i ∈ U := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi⟩
    rcases hi.1 with h | h
    · omega
    · have := lt_of_initVal h
      omega
  obtain ⟨S, meets, avoids⟩ := peel need knight D K
    (fun j hj => h1 n hn hz j hj.1 hj.2)
    (fun T ne ht => by
      obtain ⟨k, hk, p, hp, move⟩ := h2 n hn hz T ne ht
      exact ⟨k, hk, p, hp, fun j hj => move j hj.1 hj.2⟩)
    U (fun _ hi => (Finset.mem_filter.mp hi).2)
  apply (support_iff _ hz).mpr
  simp only [tab_length]
  refine ⟨fun p => S p ∧ free p, ?_⟩
  intro j _ hj
  refine ⟨fun h p hp use => use.2 j hj h hp, ?_, ?_⟩
  · intro h
    obtain ⟨p, ⟨hp, f⟩, s⟩ := meets j ⟨hj, h⟩
    exact ⟨p, hp, s, f⟩
  · intro h old
    obtain ⟨p, hp, miss⟩ := avoids j (mem j ⟨hj, old, h⟩)
    exact ⟨p, hp, fun use => miss use.1⟩

theorem main : H1 → H2 → OMA.R_oeis_a257112_R1.H1 := by
  intro h1 h2
  have positive : ∀ n, 0 ∉ tab n := by
    intro n
    induction n with
    | zero => simp [tab]
    | succ n ih =>
      have h : 0 < next (tab n) := by
        unfold next
        rw [tab_length]
        split
        · omega
        · exact (Nat.sInf_mem (continue_at h1 h2 n (by omega) ih)).1
      rw [tab, List.mem_append, List.mem_singleton]
      exact fun bad => bad.elim ih h.ne
  exact fun n hn => continue_at h1 h2 n hn (positive n)

end OMA.R_oeis_a257112_R1_H1_R1
