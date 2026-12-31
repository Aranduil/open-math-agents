import OMAReductions.R_oeis_a247225_R1

-- Reduction oeis-a247225.R1.H1.R2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A247225
-- The list indexing below adapts the private lemmas in @RoaringRagnar's
-- reduction oeis-a247225.R1 (#95744). The new divisor count starts at forcedDivisor.

/-!
Let x = a(n) for n ≥ 5 and choose any prime p shared with a(n−3).
Every divisor of x containing p has appeared by n. Let m ≥ 6 have all
its prime divisors in x, and let t count the primes of x outside m and p.
There are at least 2^t such divisors whose prime factors include all of m's.
If m is still missing at n+3, each of those terms yields, three steps later,
a distinct entry below m outside the initial four values. Only m−5 slots
exist. Thus m ≤ 2^t + 4 forces appearance by n+3.

In particular, covering every finite set of primes by one term suffices
to hit every positive integer, even with repeated prime factors. H1 and H2
split this covering problem into the odd primes and the extension by 2.
Both are open. No parity pattern of the sequence is assumed.
-/

namespace OMA.R_oeis_a247225_R1_H1_R2
open OMA.S_oeis_a247225 Finset

lemma len (k : ℕ) : (terms k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma seqPrefix {j k : ℕ} (h : j ≤ k) : (terms j).reverse <+: (terms k).reverse := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => simpa [terms] using ih.trans (List.prefix_append _ [next (terms k)])

lemma stable {j k i : ℕ} (h : j ≤ k) (hi : i < j + 4) :
    (terms k).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  obtain ⟨l, hl⟩ := seqPrefix h
  rw [← hl, List.getD_append]
  simpa [len] using hi

lemma atList {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 4) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  rcases le_total k n with h | h
  · exact stable h (by omega)
  · exact (stable h (by omega)).symm

lemma atNext (k : ℕ) : a (k+5) = next (terms k) := by
  rw [atList (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [len]
  · simp [len]

lemma atThird (k : ℕ) : (terms k).getD 2 0 = a (k+2) := by
  rw [atList (k := k) (by omega) (by omega), List.getD_reverse]
  · rw [len, show k+4-1-(k+2-1) = 2 by omega]
  · rw [len]; omega

lemma mem {k x : ℕ} : x ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k+4 ∧ a i = x := by
  rw [← List.mem_reverse]
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
    have : j < k+4 := by simpa [len] using hj
    refine ⟨j+1, by omega, by omega, ?_⟩
    rw [atList (k := k) (by omega) (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem _ 0 hj, he]
  · rintro ⟨i, hi, hk, rfl⟩
    have h : i-1 < (terms k).reverse.length := by simp [len]; omega
    rw [atList hi hk, List.getD_eq_getElem _ 0 h]
    exact List.getElem_mem _

lemma initial : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 4 = 5 := by
  rw [atList (k := 0) (n := 1) (by decide) (by decide),
      atList (k := 0) (n := 2) (by decide) (by decide),
      atList (k := 0) (n := 3) (by decide) (by decide),
      atList (k := 0) (n := 4) (by decide) (by decide)]
  decide

-- Existence follows simply by taking a large power of the third entry.
lemma chooseNext (l : List ℕ) (h : 1 < l.getD 2 0)
    (hc : Nat.Coprime (l.getD 2 0) (l.getD 0 0 * l.getD 1 0)) :
    1 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 2 0) ∧
    Nat.Coprime (next l) (l.getD 0 0 * l.getD 1 0) := by
  let w := l.getD 2 0 ^ (l.sum+1)
  have big : l.sum < w := (Nat.lt_succ_self _).trans (Nat.lt_pow_self h)
  have hd : l.getD 2 0 ∣ w := dvd_pow_self _ (by omega)
  have z : 0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 2 0) ∧
      Nat.Coprime (next l) (l.getD 0 0 * l.getD 1 0) := by
    unfold next
    refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < m.gcd (l.getD 2 0) ∧
      Nat.Coprime m (l.getD 0 0 * l.getD 1 0)}) ?_
    exact ⟨w, by omega, fun he => big.not_ge (List.le_sum_of_mem he),
      by rw [Nat.gcd_eq_right hd]; exact h, hc.pow_left _⟩
  exact ⟨z.2.2.1.trans_le (Nat.gcd_le_left _ z.1), z.2⟩

lemma state (k : ℕ) :
    1 < (terms k).getD 0 0 ∧ 1 < (terms k).getD 1 0 ∧ 1 < (terms k).getD 2 0 ∧
    Nat.Coprime ((terms k).getD 1 0) ((terms k).getD 0 0) ∧
    Nat.Coprime ((terms k).getD 2 0) ((terms k).getD 0 0 * (terms k).getD 1 0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨u,v,w,b,c⟩ := ih
    obtain ⟨g,_,_,d⟩ := chooseNext (terms k) w c
    obtain ⟨d₀,d₁⟩ := Nat.coprime_mul_iff_right.mp d
    exact ⟨g,u,v,d₀.symm,d₁.symm.mul_right b⟩

lemma step (k : ℕ) :
    1 < a (k+5) ∧ a (k+5) ∉ terms k ∧ 1 < Nat.gcd (a (k+5)) (a (k+2)) ∧
    Nat.Coprime (a (k+5)) ((terms k).getD 0 0 * (terms k).getD 1 0) := by
  rw [atNext, ← atThird]
  exact chooseNext (terms k) (state k).2.2.1 (state k).2.2.2.2

lemma forcedDivisor {k d p : ℕ} (hp : p.Prime) (ha : p ∣ a (k+2))
    (hd : d ∣ a (k+5)) (hpd : p ∣ d) :
    ∃ j, 2 ≤ j ∧ j ≤ k+5 ∧ a j = d := by
  have hx := (step k).1
  have pos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < a (k+5))
  have hbig := (Nat.le_of_dvd pos hpd).trans' hp.two_le
  by_cases h : d ∈ terms k
  · obtain ⟨j,hj,hk,he⟩ := mem.mp h
    have : j ≠ 1 := by rintro rfl; have := initial.1; omega
    exact ⟨j,by omega,by omega,he⟩
  have hg := hp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left (a (k+2)) pos) (Nat.dvd_gcd hpd ha))
  have hl : a (k+5) ≤ d := by
    have hc := (step k).2.2.2.of_dvd_left hd
    rw [atNext]
    exact Nat.sInf_le ⟨pos,h,by rw [atThird]; exact hg,hc⟩
  exact ⟨k+5,by omega,le_rfl,le_antisymm hl (Nat.le_of_dvd (by omega) hd)⟩

lemma later_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 5 ≤ j) (hij : i < j) : a i ≠ a j := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k + 5 := ⟨j-5,by omega⟩
  intro he
  exact (step k).2.1 (mem.mpr ⟨i,hi,by omega,he⟩)

lemma jump_inj {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (he : a (i+3) = a (j+3)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (later_ne (by omega) (by omega) (by omega) he)
  · exact h
  · exact False.elim (later_ne (by omega) (by omega) (by omega) he.symm)

lemma jump_small {i m L : ℕ} (hi : 2 ≤ i) (hL : i ≤ L) (hm : 1 < m)
    (hs : m.primeFactors ⊆ (a i).primeFactors)
    (miss : ∀ j, 1 ≤ j → j ≤ L+3 → a j ≠ m) :
    a (i+3) ∈ (Ico 4 m).erase 5 := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpa := Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
  have hg := hp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left (a (k+2)) (by omega : 0 < m)) (Nat.dvd_gcd hd hpa))
  have hc : Nat.Coprime m ((terms k).getD 0 0 * (terms k).getD 1 0) := by
    apply Nat.coprime_of_dvd
    intro q hq hqm
    have hqa := Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hq,hqm,by omega⟩))
    rw [← atThird] at hqa
    exact hq.coprime_iff_not_dvd.mp ((state k).2.2.2.2.of_dvd_left hqa)
  have hnew : m ∉ terms k := by
    intro hx
    obtain ⟨j,hj,hk,he⟩ := mem.mp hx
    exact miss j hj (by omega) he
  have hl : a (k+5) ≤ m := by
    rw [atNext]
    exact Nat.sInf_le ⟨by omega,hnew,by rw [atThird]; exact hg,hc⟩
  have ht := miss (k+5) (by omega) (by omega)
  have h₂ := later_ne (i:=2) (j:=k+5) (by decide) (by omega) (by omega)
  have h₃ := later_ne (i:=3) (j:=k+5) (by decide) (by omega) (by omega)
  have h₄ := later_ne (i:=4) (j:=k+5) (by decide) (by omega) (by omega)
  obtain ⟨_, hh₂, hh₃, hh₄⟩ := initial
  have hg' := (step k).1
  rw [show k+2+3=k+5 by omega, mem_erase, mem_Ico]
  omega

/-- A finite deadline for an arbitrary target m. The common prime p is any
prime shared by the observed term and its anchor three steps earlier. -/
theorem deadline {k p m : ℕ} (hp : p.Prime) (ha : p ∣ a (k+2)) (hx : p ∣ a (k+5))
    (hm : 5 < m) (hs : m.primeFactors ⊆ (a (k+5)).primeFactors)
    (bound : m ≤ 2 ^ ((a (k+5)).primeFactors \ insert p m.primeFactors).card + 4) :
    ∃ j, 1 ≤ j ∧ j ≤ k+8 ∧ a j = m := by
  classical
  by_contra! miss
  let X := (a (k+5)).primeFactors
  let A := insert p m.primeFactors
  let T := X \ A
  have hX : a (k+5) ≠ 0 := by have := (step k).1; omega
  have hs' : A ⊆ X := insert_subset (Nat.mem_primeFactors.mpr ⟨hp,hx,hX⟩) hs
  have each (u : Finset ℕ) (hu : u ∈ T.powerset) :
      ∃ j, 2 ≤ j ∧ j ≤ k+5 ∧ (a j).primeFactors = A ∪ u := by
    have sub : A ∪ u ⊆ X :=
      union_subset hs' ((mem_powerset.mp hu).trans sdiff_subset)
    let d := ∏ q ∈ A ∪ u, q
    have hd : d.primeFactors = A ∪ u :=
      Nat.primeFactors_prod fun _ hq => Nat.prime_of_mem_primeFactors (sub hq)
    have pd : p ∣ d := Nat.dvd_of_mem_primeFactors (by
      rw [hd]; exact mem_union_left _ (mem_insert_self _ _))
    have dvd : d ∣ a (k+5) :=
      (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) sub).trans (Nat.prod_primeFactors_dvd _)
    obtain ⟨j,hj,hl,e⟩ := forcedDivisor hp ha dvd pd
    exact ⟨j,hj,hl,e.symm ▸ hd⟩
  choose! J hJ using each
  have restore (u : Finset ℕ) (hu : u ∈ T.powerset) :
      (a (J u)).primeFactors \ A = u := by
    rw [(hJ u hu).2.2]
    ext x
    have h := mem_powerset.mp hu
    have hnot : x ∈ u → x ∉ A := fun hxu => (mem_sdiff.mp (h hxu)).2
    simp only [mem_sdiff, mem_union]
    tauto
  have le : T.powerset.card ≤ ((Ico 4 m).erase 5).card := by
    apply card_le_card_of_injOn (fun u => a (J u + 3))
    · intro u hu
      have h := hJ u hu
      apply jump_small h.1 h.2.1 (by omega) _ miss
      rw [h.2.2]
      exact (subset_insert p _).trans subset_union_left
    · intro u hu v hv e
      have h := jump_inj (hJ u hu).1 (hJ v hv).1 e
      exact (restore u hu).symm.trans (by rw [h,restore v hv])
  rw [card_powerset,card_erase_of_mem (mem_Ico.mpr ⟨by decide,hm⟩),Nat.card_Ico] at le
  change m ≤ 2 ^ T.card + 4 at bound
  omega

/-- Odd primes in a prescribed finite set occur together in some term. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    ∃ k : ℕ, S ⊆ (a (k+5)).primeFactors

/-- The prime factors of each odd term occur together in an even term. -/
def H2 : Prop :=
  ∀ k : ℕ, ¬ 2 ∣ a (k+5) →
    ∃ j : ℕ, 2 ∣ a (j+5) ∧ (a (k+5)).primeFactors ⊆ (a (j+5)).primeFactors

lemma together (h₁ : H1) (h₂ : H2) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    ∃ k : ℕ, S ⊆ (a (k+5)).primeFactors := by
  obtain ⟨k,hk⟩ := h₁ (S.erase 2) (by
    intro p h
    obtain ⟨h,h'⟩ := mem_erase.mp h
    exact ⟨hs _ h',h⟩)
  obtain ⟨j,hj,he⟩ : ∃ j : ℕ, 2 ∣ a (j+5) ∧
      (a (k+5)).primeFactors ⊆ (a (j+5)).primeFactors := by
    by_cases h : 2 ∣ a (k+5)
    · exact ⟨k,h,Subset.rfl⟩
    · exact h₂ k h
  refine ⟨j,?_⟩
  intro p hp
  by_cases e : p = 2
  · subst p
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hj,by have := (step j).1; omega⟩
  · exact he (hk (mem_erase.mpr ⟨e,hp⟩))

theorem richTerm {k m : ℕ} (hm : 5 < m) (hs : m.primeFactors ⊆ (a (k+5)).primeFactors)
    (bound : m ≤ 2 ^ ((a (k+5)).primeFactors.card - m.primeFactors.card - 1) + 4) :
    ∃ j, 1 ≤ j ∧ j ≤ k+8 ∧ a j = m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (ne_of_gt (step k).2.2.1)
  have hx := hd.trans (Nat.gcd_dvd_left _ _)
  have ha := hd.trans (Nat.gcd_dvd_right _ _)
  apply deadline hp ha hx hm hs
  apply bound.trans
  apply Nat.add_le_add_right
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hsub : insert p m.primeFactors ⊆ (a (k+5)).primeFactors :=
    insert_subset (Nat.mem_primeFactors.mpr ⟨hp,hx,by have := (step k).1; omega⟩) hs
  rw [card_sdiff_of_subset hsub]
  have := card_insert_le p m.primeFactors
  omega

theorem allValues (h₁ : H1) (h₂ : H2) : ∀ m : ℕ, 1 ≤ m → ∃ j, 1 ≤ j ∧ a j = m := by
  intro m hm
  by_cases h : 5 < m
  · obtain ⟨T,ht,card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq
      (m.primeFactors.card + m + 1)
    obtain ⟨k,hk⟩ := together h₁ h₂ (m.primeFactors ∪ T) (by
      intro p hp
      rcases mem_union.mp hp with u|v
      · exact Nat.prime_of_mem_primeFactors u
      · exact ht v)
    have l := card_le_card (subset_union_right.trans hk : T ⊆ _)
    have hpow : m ≤ 2 ^ ((a (k+5)).primeFactors.card - m.primeFactors.card - 1) + 4 := by
      have H := Nat.lt_pow_self (n := (a (k+5)).primeFactors.card - m.primeFactors.card - 1)
        (by decide : 1 < 2)
      omega
    obtain ⟨j,hj,_,e⟩ := richTerm h (subset_union_left.trans hk) hpow
    exact ⟨j,hj,e⟩
  · interval_cases m
    · exact ⟨1,le_rfl,initial.1⟩
    · exact ⟨2,by decide,initial.2.1⟩
    · exact ⟨3,by decide,initial.2.2.1⟩
    · simpa using OMA.R_oeis_a247225_R1.appears_prime_power 2 2 Nat.prime_two
    · exact ⟨4,by decide,initial.2.2.2⟩

theorem criterion : H1 ∧ H2 ↔ ∀ m : ℕ, 1 ≤ m → ∃ j, 1 ≤ j ∧ a j = m := by
  refine ⟨fun h => allValues h.1 h.2, ?_⟩
  intro h
  have mult (d : ℕ) (hd : 0 < d) : ∃ k, d ∣ a (k+5) := by
    obtain ⟨j,hj,e⟩ := h (6*d) (by omega)
    have hj' : 5 ≤ j := by
      by_contra! hl
      obtain ⟨a1,a2,a3,a4⟩ := initial
      interval_cases j <;> omega
    exact ⟨j-5,by rw [Nat.sub_add_cancel hj',e]; exact dvd_mul_left d 6⟩
  constructor
  · intro S hs
    obtain ⟨k,dvd⟩ := mult (∏ p ∈ S, p) (prod_pos fun p hp => (hs p hp).1.pos)
    refine ⟨k, ?_⟩
    have H := Nat.primeFactors_mono dvd (by have := (step k).1; omega)
    rwa [Nat.primeFactors_prod (fun p hp => (hs p hp).1)] at H
  · intro k _
    obtain ⟨j,dvd⟩ := mult (2*a (k+5)) (by have := (step k).1; omega)
    exact ⟨j,(dvd_mul_right 2 _).trans dvd,
      Nat.primeFactors_mono ((dvd_mul_left _ _).trans dvd) (by have := (step j).1; omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1.H1 := by
  intro h₁ h₂ m hm _ miss
  obtain ⟨j,hj,e⟩ := allValues h₁ h₂ m (by omega)
  exact False.elim (miss j hj e)

end OMA.R_oeis_a247225_R1_H1_R2
