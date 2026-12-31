import OMAReductions.R_oeis_a236108_R1

-- Reduction oeis-a236108.R1.H2.R2 of step oeis-a236108.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a236108_R1_H2_R2

open Finset Nat.Partition OMA.S_oeis_a236108

-- The recurrence and monotonicity are adapted from @remuonageru.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374976
private lemma monotonic : Monotone (fun n => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Fintype.card_congr
    (partitionWithPartEquiv (a := 1) (n := n+1) le_rfl (by omega))
  exact h.symm.le.trans (Fintype.card_subtype_le _)

/- The three possible edges between prime partition numbers below P(77). -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private lemma catalogue :
    (∀ p : ℕ, p < 10619863 → p.Prime → IsPartNum p →
      p ∈ ([2,3,5,7,11,101,17977] : List ℕ)) ∧
    (∀ p q : ℕ, p < q → q < 10619863 → p.Prime → q.Prime →
      IsPartNum p → IsPartNum q → IsPartNum (p*q) →
      (p = 2 ∧ q = 11) ∨ (p = 3 ∧ q = 5) ∨ (p = 7 ∧ q = 11)) := by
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

  -- Base 10^8 digits encode a row. Both the base case and every cell
  -- of the recurrence are checked, so no assumption on carries is needed.
  let row : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) 1 (fun a prev =>
      prev * ((100000000^((a+1)*78)-1) / (100000000^(a+1)-1)) % 100000000^78)
  let value (m n : ℕ) := row m / 100000000^n % 100000000
  have initial : ∀ n : Fin 78, value 0 n.val = if n.val = 0 then 1 else 0 := by
    unfold value row
    decide +kernel
  have step : ∀ a : Fin 77, ∀ n : Fin 78,
      value (a.val+1) n.val = value a.val n.val +
        if a.val+1 ≤ n.val then value (a.val+1) (n.val-(a.val+1)) else 0 := by
    unfold value row
    decide +kernel
  have correct (s : ℕ) : ∀ a n : ℕ, a+n = s → a ≤ 77 → n ≤ 77 →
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

  have certified (n : ℕ) (hn : n ≤ 77) :
      Fintype.card (Nat.Partition n) = value 77 n :=
    (full 77 n hn).symm.trans (correct (77+n) 77 n rfl le_rfl hn)

  have last : value 77 77 = 10619863 := by
    unfold value row
    decide +kernel
  have bound (x : ℕ) (lt : x < 10619863) (h : IsPartNum x) :
      ∃ n : Fin 77, value 77 n.val = x := by
    obtain ⟨n,hn⟩ := h
    have b : n < 77 := by
      by_contra! hh
      have ge : Fintype.card (Nat.Partition 77) ≤ Fintype.card (Nat.Partition n) := monotonic hh
      rw [certified 77 le_rfl, last, hn] at ge
      omega
    exact ⟨⟨n,b⟩,(certified n b.le).symm.trans hn⟩
  let primes : Fin 7 → ℕ := ![2,3,5,7,11,101,17977]
  -- A candidate proper factor of each composite count.
  let factor (n : ℕ) := ([1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 2, 2, 7, 1, 3, 2, 3, 3, 5, 2, 3, 2, 2, 5, 3, 2, 2, 2, 2, 5, 2, 2, 3, 3, 2, 3, 1, 7, 5, 3, 2, 3, 2, 3, 5, 2, 2, 2, 3, 5, 2, 3, 3, 3, 5, 2, 11, 2, 2, 2, 17, 3, 2, 3, 2, 2, 2, 1181, 3, 5, 2, 3, 11, 23, 2, 2, 7] : List ℕ).getD n 1
  have fact : ∀ n : Fin 77, value 77 n.val < 2 ∨ (∃ i : Fin 7, value 77 n.val = primes i) ∨
      (1 < factor n.val ∧ factor n.val < value 77 n.val ∧ factor n.val ∣ value 77 n.val) := by
    unfold factor value row primes
    decide +kernel
  have classify (x : ℕ) (lt : x < 10619863) (hx : x.Prime) (h : IsPartNum x) :
      ∃ i : Fin 7, x = primes i := by
    obtain ⟨n,hn⟩ := bound _ lt h
    have f := fact n
    rw [hn] at f
    rcases f with h | h | ⟨h1, h2, hd⟩
    · exact False.elim (hx.two_le.not_gt h)
    · exact h
    · rcases (Nat.dvd_prime hx).mp hd with he | he <;> omega
  have list : ∀ i, primes i ∈ ([2,3,5,7,11,101,17977] : List ℕ) := by
    unfold primes
    decide +kernel
  have prod : ∀ i j, primes i < primes j → primes i * primes j < 10619863 := by
    unfold primes
    decide +kernel
  have edges : ∀ i j, primes i < primes j → ∀ n : Fin 77, value 77 n.val = primes i * primes j →
      (primes i = 2 ∧ primes j = 11) ∨ (primes i = 3 ∧ primes j = 5) ∨
      (primes i = 7 ∧ primes j = 11) := by
    unfold primes value row
    decide +kernel
  constructor
  · intro p lt hp h
    obtain ⟨i,rfl⟩ := classify _ lt hp h
    exact list i
  · intro p q lt hu hp hq h k u
    obtain ⟨i,rfl⟩ := classify _ (lt.trans hu) hp h
    obtain ⟨j,rfl⟩ := classify _ hu hq k
    obtain ⟨n,hn⟩ := bound _ (prod i j lt) u
    exact edges i j lt n hn

/-- One large prime and one of the three possible small pairs. -/
def H1 : Prop :=
  ∀ p q r : ℕ, ((p = 2 ∧ q = 11) ∨ (p = 3 ∧ q = 5) ∨ (p = 7 ∧ q = 11)) →
    10619863 ≤ r → r.Prime → IsPartNum r → IsPartNum (p*r) → ¬ IsPartNum (q*r)

/-- One small prime and two large primes. -/
def H2 : Prop :=
  ∀ p q r : ℕ, p ∈ ([2,3,5,7,11,101,17977] : List ℕ) →
    10619863 ≤ q → q < r → q.Prime → r.Prime →
    IsPartNum q → IsPartNum r → IsPartNum (p*q) → IsPartNum (p*r) → ¬ IsPartNum (q*r)

/-- Three large primes in strictly increasing order. -/
def H3 : Prop :=
  ∀ p q r : ℕ, 10619863 ≤ p → p < q → q < r → p.Prime → q.Prime → r.Prime →
    IsPartNum p → IsPartNum q → IsPartNum r →
    IsPartNum (p*q) → IsPartNum (p*r) → ¬ IsPartNum (q*r)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a236108_R1.H2 := by
  intro h1 h2 h3
  have ordered (p q r : ℕ) (lt₁ : p < q) (lt₂ : q < r)
      (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
      (a : IsPartNum p) (b : IsPartNum q) (c : IsPartNum r)
      (d : IsPartNum (p*q)) (e : IsPartNum (p*r)) (f : IsPartNum (q*r)) : False := by
    rcases lt_or_ge q 10619863 with hq' | hq'
    · have edge := catalogue.2 p q lt₁ hq' hp hq a b d
      rcases lt_or_ge r 10619863 with hr' | hr'
      · have edge' := catalogue.2 q r lt₂ hr' hq hr b c f
        omega
      · exact h1 p q r edge hr' hr c e f
    · rcases lt_or_ge p 10619863 with hp' | hp'
      · exact h2 p q r (catalogue.1 p hp' hp a) hq' lt₂ hq hr b c d e f
      · exact h3 p q r hp' lt₁ lt₂ hp hq hr a b c d e f
  rintro p q r hp hq hr pq pr qr ⟨a,b,c,d,e,f⟩
  have d' : IsPartNum (q*p) := mul_comm p q ▸ d
  have e' : IsPartNum (r*p) := mul_comm p r ▸ e
  have f' : IsPartNum (r*q) := mul_comm q r ▸ f
  rcases lt_or_gt_of_ne pq with t | t
  · rcases lt_or_gt_of_ne qr with u | u
    · exact ordered p q r t u hp hq hr a b c d e f
    · rcases lt_or_gt_of_ne pr with v | v
      · exact ordered p r q v u hp hr hq a c b e d f'
      · exact ordered r p q v t hr hp hq c a b e' f' d
  · rcases lt_or_gt_of_ne pr with u | u
    · exact ordered q p r t u hq hp hr b a c d' f e
    · rcases lt_or_gt_of_ne qr with v | v
      · exact ordered q r p v u hq hr hp b c a f d' e'
      · exact ordered r q p v t hr hq hp c b a f' e' d'

end OMA.R_oeis_a236108_R1_H2_R2
