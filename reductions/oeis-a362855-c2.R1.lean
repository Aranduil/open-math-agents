import OMAStatements.S_oeis_a362855_c2

/-!
It suffices to find arbitrarily late powers of two.
A late binary power is preceded either by a term allowing every choice
or by an odd term y. In the latter case the odd radical C of y has
already occurred. The controller C forces 2C into the prefix by the
next step. Every prime active up to that binary power divides 2C.
The occurrence of 2C therefore permits an unrestricted choice.
A fresh prime shows these unrestricted choices are arbitrarily late.
-/

namespace OMA.R_oeis_a362855_c2_R1
open OMA.S_oeis_a362855_c2

/-- Arbitrarily late terms with no prime factors outside 2 and 3. -/
def H1 : Prop := ∀ N : ℕ, ∃ n e f : ℕ, N ≤ n ∧ a (n+5) = 2^e * 3^f

/-- Descent in the exponent of 3 among such terms. -/
def H2 : Prop := ∀ n e f : ℕ, a (n+5) = 2^e * 3^(f+1) →
    ∃ j u v : ℕ, n < j ∧ v ≤ f ∧ a (j+5) = 2^u * 3^v

-- The prefix and active-prime lemmas through fresh_prime are adapted
-- from the reduction by @i-qedaudit on the original sequence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma controller_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma controller_dvd_iff {x y m : ℕ} (hm : m ≠ 0) :
    kOf x y ∣ m ↔ ∀ p ∈ x.primeFactors, ¬ p ∣ y → p ∣ m := by
  constructor
  · intro hd p hp hy
    have hmem : p ∈ (x.primeFactors.filter fun z => ¬ z ∣ y) := Finset.mem_filter.mpr ⟨hp,hy⟩
    exact (Finset.dvd_prod_of_mem id hmem).trans hd
  · intro h
    have hs : (x.primeFactors.filter fun p => ¬ p ∣ y) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hx).1,h p hx hy,hm⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma le_sum_of_entry {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma selection (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧
      kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ next L := by
  let k := kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
  have hk : 0 < k := controller_pos _ _
  have hb : L.sum < k*(L.sum+1) := by
    have := Nat.mul_le_mul_right (L.sum+1) (show 1 ≤ k from hk)
    simpa using (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa using this : L.sum+1 ≤ k*(L.sum+1)))
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ k ∣ m})
  exact ⟨k*(L.sum+1),by omega,fun hn => hb.not_ge (le_sum_of_entry hn),dvd_mul_right k _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma size_tab (n : ℕ) : (tab n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma tab_stable {u v i : ℕ} (huv : u ≤ v) (hi : i < (tab u).length) :
    (tab v).getD i 0 = (tab u).getD i 0 := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    rw [tab, List.getD_append, ih]
    rw [size_tab] at *
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma value_tab {n i : ℕ} (hi : i < n+3) : (tab n).getD i 0 = a (i+1) := by
  change _ = (tab (i+1)).getD i 0
  rcases le_total n (i+1) with h|h
  · exact (tab_stable h (by simpa [size_tab] using hi)).symm
  · exact tab_stable h (by rw [size_tab]; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma history_iff {v n : ℕ} :
    v ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i = v := by
  constructor
  · intro hv
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hv
    have hj' := hj
    rw [size_tab] at hj'
    exact ⟨j+1,by omega,by omega,(value_tab hj').symm.trans ((List.getD_eq_getElem _ 0 hj).trans he)⟩
  · rintro ⟨i,hi,hj,he⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj' : j < n+3 := by omega
    have hj'' : j < (tab n).length := by rwa [size_tab]
    rw [← he, ← value_tab hj', List.getD_eq_getElem _ 0 hj'']
    exact List.getElem_mem _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma next_eq_term (n : ℕ) : next (tab n) = a (n+4) := by
  have he := value_tab (n := n+1) (i := n+3) (by omega)
  rw [tab, List.getD_append_right, size_tab, Nat.sub_self] at he
  · exact he
  · rw [size_tab]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma selected (n : ℕ) :
    0 < a (n+4) ∧ a (n+4) ∉ tab n ∧ kOf (a (n+2)) (a (n+3)) ∣ a (n+4) := by
  have h := selection (tab n)
  rw [next_eq_term, size_tab, show n+3-2=n+1 by omega, show n+3-1=n+2 by omega,
    value_tab (show n+1<n+3 by omega), value_tab (show n+2<n+3 by omega)] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma eligible {n m : ℕ} (hm : 0 < m) (hnew : m ∉ tab n)
    (hdiv : kOf (a (n+2)) (a (n+3)) ∣ m) : a (n+4) ≤ m := by
  rw [← next_eq_term]
  apply Nat.sInf_le
  refine ⟨hm,hnew,?_⟩
  rw [size_tab, show n+3-2=n+1 by omega, show n+3-1=n+2 by omega,
    value_tab (show n+1<n+3 by omega), value_tab (show n+2<n+3 by omega)]
  exact hdiv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma seed_one : a 1 = 1 := (value_tab (n:=0) (i:=0) (by decide)).symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma seed_two : a 2 = 2 := (value_tab (n:=0) (i:=1) (by decide)).symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma seed_three : a 3 = 3 := (value_tab (n:=0) (i:=2) (by decide)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : 4 ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact (selected j).1
  · interval_cases i <;> simp [seed_one, seed_two, seed_three]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma future_distinct : Function.Injective (fun n => a (n+4)) := by
  have hd {i j : ℕ} (h : i<j) : a (i+4) ≠ a (j+4) := by
    intro he
    exact (selected j).2.1 (history_iff.mpr ⟨i+4,by omega,by omega,he⟩)
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (hd h he).elim
  · exact h
  · exact (hd h he.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < a (n+4) :=
  Filter.eventually_atTop.mp (future_distinct.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma earlier_mem {n j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ n+3) : a j ∈ tab n :=
  history_iff.mpr ⟨j,hj,hj',rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma history_mono {u v x : ℕ} (huv : u ≤ v) (hx : x ∈ tab u) : x ∈ tab v := by
  obtain ⟨i,hi,hb,he⟩ := history_iff.mp hx
  exact history_iff.mpr ⟨i,hi,by omega,he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma controller_dvd_left {x y : ℕ} (hx : 0 < x) : kOf x y ∣ x :=
  (controller_dvd_iff hx.ne').mpr fun _ hp _ => (Nat.mem_primeFactors.mp hp).2.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma pair_support {n p : ℕ} (hp : p.Prime) :
    (∃ x ∈ tab n, p ∣ x) ↔ p ∣ a (n+2) ∨ p ∣ a (n+3) := by
  induction n with
  | zero =>
    simp only [tab, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x,rfl|rfl|rfl,hd⟩
      · exact (hp.not_dvd_one hd).elim
      · exact Or.inl hd
      · exact Or.inr hd
    · rintro (h|h)
      · exact ⟨2,Or.inr (Or.inl rfl),h⟩
      · exact ⟨3,Or.inr (Or.inr rfl),h⟩
  | succ n ih =>
    constructor
    · rintro ⟨x,hx,hd⟩
      rw [tab, List.mem_append, List.mem_singleton, next_eq_term] at hx
      rcases hx with hx|rfl
      · rcases ih.mp ⟨x,hx,hd⟩ with h|h
        · by_cases hy : p ∣ a (n+3)
          · exact Or.inl hy
          · have hm := Nat.mem_primeFactors.mpr ⟨hp,h,(positive (i:=n+2) (by omega)).ne'⟩
            exact Or.inr ((controller_dvd_iff (selected n).1.ne').mp (selected n).2.2 p hm hy)
        · exact Or.inl h
      · exact Or.inr hd
    · rintro (h|h)
      · exact ⟨_,earlier_mem (by omega) (by omega),h⟩
      · exact ⟨_,earlier_mem (by omega) (by omega),h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma debut {n p : ℕ} (hp : p.Prime) (fresh : ∀ x ∈ tab n, ¬ p ∣ x) (hd : p ∣ a (n+4)) :
    a (n+4) = kOf (a (n+2)) (a (n+3)) * p ∧
      ∀ d, 0 < d → d < p → kOf (a (n+2)) (a (n+3))*d ∈ tab n := by
  let k := kOf (a (n+2)) (a (n+3))
  have hk : 0 < k := controller_pos _ _
  have free : k*p ∉ tab n := fun h => fresh _ h (dvd_mul_left p k)
  have ub' : a (n+4) ≤ k*p :=
    eligible (Nat.mul_pos hk hp.pos) free (dvd_mul_right k p)
  obtain ⟨b, hb⟩ := (selected n).2.2
  change a (n+4) = k*b at hb
  have hpk : ¬p ∣ k := fun h => fresh _ (earlier_mem (j:=n+2) (by omega) (by omega))
    (h.trans (controller_dvd_left (positive (by omega))))
  have hpb : p ∣ b := (hp.dvd_mul.mp (hb ▸ hd)).resolve_left hpk
  have hbpos : 0 < b := by
    by_contra! hh
    have : b = 0 := by omega
    have := (selected n).1
    simp_all
  have hb1 := Nat.le_of_dvd hbpos hpb
  have hb2 : b ≤ p := Nat.le_of_mul_le_mul_left (hb ▸ ub') hk
  have he : a (n+4) = k*p := by rwa [show b=p by omega] at hb
  refine ⟨he,fun d hdp hlt => ?_⟩
  by_contra hnew
  have hh := eligible (Nat.mul_pos hk hdp) hnew (dvd_mul_right k d)
  exact (Nat.mul_lt_mul_of_pos_left hlt hk).not_ge (he ▸ hh)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma ordered_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (n : ℕ) :
    (∃ x ∈ tab n, q ∣ x) → ∃ x ∈ tab n, p ∣ x := by
  induction n with
  | zero =>
    rintro ⟨x,hx,hd⟩
    have hxpos : 0 < x := by simp [tab] at hx; rcases hx with rfl|rfl|rfl <;> decide
    have hxb : x ≤ 3 := by simp [tab] at hx; rcases hx with rfl|rfl|rfl <;> decide
    have := Nat.le_of_dvd hxpos hd
    have := hp.two_le
    have he : p=2 := by omega
    exact ⟨2,by simp [tab],by rw [he]⟩
  | succ n ih =>
    rintro ⟨x,hx,hd⟩
    by_cases old : ∃ z ∈ tab n, q ∣ z
    · obtain ⟨z,hz,hh⟩ := ih old
      exact ⟨z,history_mono (by omega) hz,hh⟩
    push Not at old
    rw [tab,List.mem_append,List.mem_singleton,next_eq_term] at hx
    rcases hx with hx|rfl
    · exact (old _ hx hd).elim
    · have hs := (debut hq old hd).2 p hp.pos hlt
      exact ⟨_,history_mono (by omega) hs,dvd_mul_left p _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma factor_by {p : ℕ} (hp : p.Prime) :
    ∃ x ∈ tab (p * ((Finset.range p).filter Nat.Prime).prod id), p ∣ x := by
  classical
  let R := ((Finset.range p).filter Nat.Prime).prod id
  let B := p*R
  have hR : 0 < R := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  by_contra! hmiss
  have bound (n : ℕ) (hn : n ≤ B) : a (n+4) ≤ B := by
    let k := kOf (a (n+2)) (a (n+3))
    have habs : ∀ x ∈ tab n, ¬ p ∣ x := fun x hx => hmiss x (history_mono hn hx)
    have hk : k ∣ R := by
      apply (controller_dvd_iff hR.ne').mpr
      intro q hq _
      have hqp := (Nat.mem_primeFactors.mp hq).1
      have hqv := (Nat.mem_primeFactors.mp hq).2.1
      have hx : a (n+2) ∈ tab n := earlier_mem (by omega) (by omega)
      have hlt : q < p := by
        rcases lt_trichotomy q p with hh|rfl|hh
        · exact hh
        · exact (habs _ hx hqv).elim
        · obtain ⟨v,hv,hpv⟩ := ordered_factors hp hqp hh n ⟨_,hx,hqv⟩
          exact (habs _ hv hpv).elim
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hqp⟩)
    have free : k*p ∉ tab n := fun hn => habs _ hn (dvd_mul_left p k)
    have ub := eligible (Nat.mul_pos (controller_pos (a (n+2)) (a (n+3))) hp.pos) free (dvd_mul_right k p)
    exact ub.trans (by simpa [B,Nat.mul_comm] using Nat.mul_le_mul_right p (Nat.le_of_dvd hR hk))
  let f : Fin (B+1) → Fin B := fun i => ⟨a (i.val+4)-1,by
    have := bound i.val (by omega)
    have := (selected i.val).1
    omega⟩
  have hin : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val he
    change a (i.val+4)-1 = a (j.val+4)-1 at hv
    have := (selected i.val).1
    have := (selected j.val).1
    have ht : a (i.val+4) = a (j.val+4) := by omega
    exact Fin.ext (future_distinct ht)
  have hh := Fintype.card_le_of_injective f hin
  simp at hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma controller_factors (x y : ℕ) :
    (kOf x y).primeFactors = x.primeFactors.filter fun q => ¬ q ∣ y :=
  Nat.primeFactors_prod fun _ hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a362855.R1.H2.R1.lean (via LTS Wiki)
lemma fresh_prime (n : ℕ) : ∃ q, q.Prime ∧ ∀ v ∈ tab n, ¬ q ∣ v := by
  obtain ⟨q,hb,hq⟩ := Nat.exists_infinite_primes ((tab n).sum+1)
  refine ⟨q,hq,fun v hv hqv => ?_⟩
  obtain ⟨i,hi,_,he⟩ := history_iff.mp hv
  have h := (Nat.le_of_dvd (he ▸ positive hi) hqv).trans (le_sum_of_entry hv)
  omega

lemma binary (h1 : H1) (h2 : H2) (N : ℕ) :
    ∃ n e : ℕ, N ≤ n ∧ a (n+5) = 2^e := by
  obtain ⟨n,e,f,hN,he⟩ := h1 N
  induction f using Nat.strong_induction_on generalizing n e with
  | h f ih =>
    cases f with
    | zero => exact ⟨n,e,hN, by simpa using he⟩
    | succ f =>
      obtain ⟨j,u,v,hj,hv,hu⟩ := h2 n e f he
      exact ih v (by omega) j u (by omega) hu

lemma prefix_two (n : ℕ) (hseen : kOf (a (n+3)) (a (n+4)) ∈ tab (n+1)) :
    2 * kOf (a (n+3)) (a (n+4)) ∈ tab (n+2) := by
  let c := kOf (a (n+3)) (a (n+4))
  have cp : 0 < c := controller_pos _ _
  by_cases h : 2*c ∈ tab (n+1)
  · exact history_mono (by omega) h
  have ub : a (n+1+4) ≤ 2*c := eligible (n:=n+1) (by omega) h (dvd_mul_left _ _)
  obtain ⟨hp,hnew,hd⟩ := selected (n+1)
  obtain ⟨d,hd⟩ := hd
  change a (n+1+4) = c*d at hd
  have hd' : d ≤ 2 := Nat.le_of_mul_le_mul_left (by rw [←hd,mul_comm]; exact ub) cp
  have hd2 : d = 2 := by
    interval_cases d
    · simp [hd] at hp
    · exact (hnew (by rw [hd,mul_one]; exact hseen)).elim
    · rfl
  rw [hd2,mul_comm] at hd
  change 2*c ∈ _
  rw [←hd]
  exact earlier_mem (by omega) (by omega)

lemma prior_step {n e : ℕ} (h : a (n+5) = 2^e) (hy : 2 ∣ a (n+4)) (m : ℕ) (hm : 0 < m) :
    kOf (a (n+3)) (a (n+4)) ∣ m := by
  apply (controller_dvd_iff hm.ne').mpr
  intro p hp hpy
  have hd : p ∣ a (n+5) := ((controller_dvd_iff (selected (n+1)).1.ne').mp
    (selected (n+1)).2.2 p hp hpy)
  rw [h] at hd
  exact (hpy (((Nat.mem_primeFactors.mp hp).1.dvd_of_dvd_pow hd).trans hy)).elim

lemma odd_seen {n e : ℕ} (h : a (n+5) = 2^e) (hy : ¬ 2 ∣ a (n+4)) :
    kOf (a (n+4)) (a (n+5)) ∈ tab (n+2) := by
  let c := kOf (a (n+4)) (a (n+5))
  have cp : 0 < c := controller_pos _ _
  have dc : kOf (a (n+2)) (a (n+3)) ∣ c := by
    apply (controller_dvd_iff cp.ne').mpr
    intro p hp hpy
    have pp := (Nat.mem_primeFactors.mp hp).1
    have hd := (controller_dvd_iff (selected n).1.ne').mp (selected n).2.2 p hp hpy
    have pn : ¬ p ∣ a (n+5) := by
      rw [h]
      intro he
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow he)
      exact hy hd
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pp,hd,(selected n).1.ne'⟩,pn⟩)
  by_cases hc : c ∈ tab n
  · exact history_mono (by omega) hc
  have hle := eligible cp hc dc
  have ge : c ≤ a (n+4) := Nat.le_of_dvd (selected n).1 (controller_dvd_left (selected n).1)
  change c ∈ tab (n+2)
  rw [le_antisymm ge hle]
  exact earlier_mem (by omega) (by omega)

lemma cover {n e : ℕ} (h : a (n+5) = 2^e) {p : ℕ} (hp : p.Prime)
    (hseen : ∃ v ∈ tab (n+2), p ∣ v) :
    p ∣ 2 * kOf (a (n+4)) (a (n+5)) := by
  by_cases hx : p ∣ a (n+5)
  · rw [h] at hx
    exact (hp.dvd_of_dvd_pow hx).trans (dvd_mul_right _ _)
  have hy : p ∣ a (n+4) := ((pair_support hp).mp hseen).resolve_right hx
  have hc : p ∈ (kOf (a (n+4)) (a (n+5))).primeFactors := by
    rw [controller_factors]
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hy,(selected n).1.ne'⟩,hx⟩
  exact ((Nat.mem_primeFactors.mp hc).2.1).trans (dvd_mul_left _ _)

lemma binary_fair (h1 : H1) (h2 : H2) {m : ℕ} (hm : 0 < m) :
    ∃ i, 1 ≤ i ∧ a i = m := by
  by_contra miss
  have absent (s : ℕ) : m ∉ tab s := fun hs => by
    obtain ⟨i,hi,_,he⟩ := history_iff.mp hs
    exact miss ⟨i,hi,he⟩
  obtain ⟨N,hN⟩ := escape m
  obtain ⟨q,hq,hfresh⟩ := fresh_prime N
  obtain ⟨v,hv,hqv⟩ := factor_by hq
  obtain ⟨n,e,hn,h⟩ := binary h1 h2 (max N (q * ((Finset.range q).filter Nat.Prime).prod id))
  have late : N ≤ n := le_trans (le_max_left _ _) hn
  by_cases he : 2 ∣ a (n+4)
  · exact (hN (n+1) (by omega)).not_ge (eligible hm (absent (n+1)) (prior_step h he m hm))
  have seen := prefix_two (n+1) (odd_seen h he)
  obtain ⟨i,hi,hu,heq⟩ := history_iff.mp seen
  have hq' := cover h hq ⟨v, history_mono
    (le_trans (le_trans (le_max_right _ _) hn) (by omega)) hv, hqv⟩
  have hi' : N+3 < i := by
    by_contra! hsmall
    exact hfresh (a i) (earlier_mem hi hsmall) (heq.symm ▸ hq')
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
  have hd : kOf (a (s+2)) (a (s+3)) ∣ m := by
    apply (controller_dvd_iff hm.ne').mpr
    intro p hp hpy
    apply False.elim
    apply hpy
    rw [heq]
    exact cover h (Nat.mem_primeFactors.mp hp).1
      ⟨a (s+2),earlier_mem (by omega) (by omega),(Nat.mem_primeFactors.mp hp).2.1⟩
  exact (hN s (by omega)).not_ge (eligible hm (absent s) hd)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362855_c2.main := by
  intro h1 h2
  refine ⟨fun _ hm => binary_fair h1 h2 hm, ?_⟩
  have uniq {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    by_cases hj : 4 ≤ j
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
      intro he
      exact (selected s).2.1 (history_iff.mpr ⟨i,hi,by omega,he⟩)
    · interval_cases j <;> interval_cases i <;> simp [seed_one,seed_two,seed_three] at *
  intro i j hi hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (uniq hi h he).elim
  · exact h
  · exact (uniq hj h he.symm).elim

end OMA.R_oeis_a362855_c2_R1
