import OMAStatements.S_oeis_a387231_c2

-- Reduction of oeis-a387231-c2, the corrected permutation question
-- Credit: @Tina-Sprant

/-!
# A387231 and local maxima at products of comparable primes

An omission m would force the following pattern. For each sufficiently
large prime p congruent to -1 modulo 2m, every product q*p with q prime
and (p+1)/2 < q <= p occurs as a strict local maximum. The key ingredient
is a shifted multiple. If an earlier value d=q*(p+1) had been selected
via a prime r outside q*p, then d-m*r would have blocked that selection.

Dirichlet gives arbitrarily large such rows. The two hypotheses compare
the number of actual maxima in each row with an elementary prime count.

The sequence, cutoff and fresh-prime lemmas are adapted from our earlier
reduction https://github.com/lefttosolve2/open-math-agents/pull/403164
and the two older reductions credited below. The fresh-prime barrier
also follows notes on oeis-a387231 and oeis-a387231-c2.
-/

namespace OMA.R_oeis_a387231_c2_R2

open OMA.S_oeis_a387231_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcd7669c698799b3fae55970032d646c411dced8/reductions/oeis-a387231.R1.lean#L16-L388 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L33-L246 (via LTS Wiki)
-- Sequence lemmas adapted from the cited reductions.
private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

private theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

private theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

private theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = (terms i).headD 0 := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons]
      by_cases h : i ≤ k
      · rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, length_terms]; omega)]
        exact ih h
      · have he : i = k + 1 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
          length_terms, show k + 1 + 1 = k + 2 by omega, Nat.sub_self]
        rfl

private theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

private theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)

private theorem a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [show k + 3 = (k + 1) + 2 by omega, a_head (k + 1), terms_succ k]
  rfl

private theorem second_at (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => exact a_one.symm
  | succ k =>
      rw [terms_succ, getD_one_cons]
      exact (a_head k).symm

private theorem head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k =>
      change next (terms k) ∈ next (terms k) :: terms k
      simp

private theorem mem_terms (k m : ℕ) :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = m := by
  induction k with
  | zero =>
      change m ∈ [2, 1] ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ a i = m
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨2, by decide, by decide, a_head 0⟩
        · exact ⟨1, by decide, by decide, a_one⟩
      · rintro ⟨i, hi, hi', rfl⟩
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · simp [a_one]
        · rw [a_head 0]
          decide
  | succ k ih =>
      rw [terms_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, he⟩)
        · exact ⟨k + 3, by omega, by omega, a_next k⟩
        · exact ⟨i, hi, by omega, he⟩
      · rintro ⟨i, hi, hik, he⟩
        by_cases h : i ≤ k + 2
        · exact Or.inr ⟨i, hi, h, he⟩
        · have h' : i = k + 3 := by omega
          rw [h', a_next] at he
          exact Or.inl he.symm

private theorem sharing_dvd {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hypos : 0 < y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hypos) (Nat.dvd_gcd hx hy))

private theorem next_spec (l : List ℕ) (hx : 1 < l.headD 0)
    (hdiff : l.headD 0 ≠ l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧
      ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd (next l) (l.headD 0)) ∨
        (l.headD 0 < l.getD 1 0 ∧ Nat.gcd (next l) (l.headD 0) = 1)) := by
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {m : ℕ | m ∈ l}) (by simp))
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ l ∧
    ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
      (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1))}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  rcases lt_or_gt_of_ne hdiff with h | h
  · obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B (l.headD 0) + 1)
    refine ⟨q, hq.pos, ?_, Or.inr ⟨h, ?_⟩⟩
    · intro hmem
      have hl := hB hmem
      change q ≤ B at hl
      have := le_max_left B (l.headD 0)
      omega
    · apply hq.coprime_iff_not_dvd.mpr
      apply Nat.not_dvd_of_pos_of_lt (by omega)
      have := le_max_right B (l.headD 0)
      omega
  · let v := l.headD 0 * (B + 1)
    have hle : B + 1 ≤ v := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨v, by omega, ?_, Or.inl ⟨h, sharing_dvd hx (dvd_mul_right _ _) dvd_rfl (by omega)⟩⟩
    intro hm
    have hh := hB hm
    change v ≤ B at hh
    omega

private theorem history (k : ℕ) : 1 ∈ terms k ∧ 1 < (terms k).headD 0 ∧
    (terms k).headD 0 ≠ (terms k).getD 1 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hs := next_spec (terms k) ih.2.1 ih.2.2
      rw [terms_succ]
      refine ⟨List.mem_cons_of_mem _ ih.1, ?_, ?_⟩
      · change 1 < next (terms k)
        have hnot : next (terms k) ≠ 1 := fun he => hs.2.1 (he.symm ▸ ih.1)
        omega
      · rw [getD_one_cons]
        change next (terms k) ≠ (terms k).headD 0
        intro he
        apply hs.2.1
        rw [he]
        exact head_mem k

/-- At each index after the two seeds, the term is the least unused positive admissible value. -/
private theorem step {n : ℕ} (hn : 3 ≤ n) :
    (∀ i, 1 ≤ i → i < n → a i ≠ a n) ∧
    ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd (a n) (a (n - 1))) ∨
      (a (n - 1) < a (n - 2) ∧ Nat.gcd (a n) (a (n - 1)) = 1)) ∧
    (∀ m, 0 < m → (∀ i, 1 ≤ i → i < n → a i ≠ m) →
      ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd m (a (n - 1))) ∨
        (a (n - 1) < a (n - 2) ∧ Nat.gcd m (a (n - 1)) = 1)) → a n ≤ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    a_next k, a_head k, ← second_at k]
  have hs := next_spec (terms k) (history k).2.1 (history k).2.2
  refine ⟨?_, hs.2.2, ?_⟩
  · intro i hi hlt h
    exact hs.2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, h⟩)
  · intro m hm fresh eligible
    unfold next
    apply Nat.sInf_le
    refine ⟨hm, ?_, eligible⟩
    intro h
    obtain ⟨i, hi, hlt, he⟩ := (mem_terms k _).mp h
    exact fresh i hi (by omega) he

private theorem a_large {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a_head]
  exact (history k).2.1

private theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h : n = 1
  · rw [h, a_one]
    decide
  · exact lt_trans zero_lt_one (a_large (by omega : 2 ≤ n))

private theorem a_injective : Function.Injective a := by
  have hlt : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    by_cases hi : i = 0
    · have hp := a_pos (show 1 ≤ j by omega)
      rw [hi] at he
      change 0 = a j at he
      omega
    by_cases hj : 3 ≤ j
    · exact (step hj).1 i (by omega) hij he
    · have h1 : i = 1 := by omega
      have ha := a_large (by omega : 2 ≤ j)
      rw [h1, a_one] at he
      omega
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt i j h he).elim
  · exact h
  · exact (hlt j i h he.symm).elim

private theorem eventually_large (m : ℕ) : ∃ N : ℕ, ∀ n > N, m < a n := by
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage a_injective.injOn).bddAbove
  refine ⟨N, ?_⟩
  intro n hn
  by_contra! h
  exact (not_le_of_gt hn) (hN (show n ∈ a ⁻¹' Set.Iic m from h))

private theorem common_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  let p := (Nat.gcd x y).minFac
  have hp := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, Nat.minFac_prime (by omega), hp.trans (Nat.gcd_dvd_left _ _),
    hp.trans (Nat.gcd_dvd_right _ _)⟩

private theorem prime_of_share {q y : ℕ} (hq : q.Prime) (h : 1 < Nat.gcd y q) : q ∣ y := by
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right y q) with he | he
  · omega
  · simpa only [he] using Nat.gcd_dvd_left y q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L407-L424 (via LTS Wiki)
private theorem arrive {i : ℕ} (hi : 2 ≤ i) :
    a (i-1) < a i ∨ a i < a (i-1) := by
  have h : a (i-1) ≠ a i := fun e => by have := a_injective e; omega
  omega

private theorem leave {i : ℕ} (hi : 2 ≤ i) :
    (a (i-1) < a i ∧ 1 < Nat.gcd (a (i+1)) (a i)) ∨
    (a i < a (i-1) ∧ Nat.gcd (a (i+1)) (a i) = 1) := by
  have h := (step (show 3 ≤ i+1 by omega)).2.1
  rwa [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h

private theorem greedy {i v : ℕ} (hi : 2 ≤ i) (hv : 0 < v)
    (fresh : ∀ j, 1 ≤ j → j ≤ i → a j ≠ v)
    (ok : (a (i-1) < a i ∧ 1 < Nat.gcd v (a i)) ∨
      (a i < a (i-1) ∧ Nat.gcd v (a i) = 1)) : a (i+1) ≤ v := by
  have h := (step (show 3 ≤ i+1 by omega)).2.2 v hv (fun j hj hji => fresh j hj (by omega))
  rw [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h
  exact h ok

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L537-L579 (via LTS Wiki)
-- Cutoff and incoming edges from the second reduction.
/-- If m is missed, a sufficiently late term is entered on a rise
exactly when it is coprime to m. This is the eligibility test from
the first reduction's every_even, isolated here for both directions. -/
private theorem classify {m : ℕ} (hm : 0 < m)
    (miss : ∀ j, 1 ≤ j → a j ≠ m) {i : ℕ} (hi : 2 ≤ i) (h : m < a (i+1)) :
    a (i-1) < a i ↔ m.Coprime (a i) := by
  have avoid := greedy (v := m) hi hm (fun j hj _ => miss j hj)
  have hp := Nat.gcd_pos_of_pos_right m (a_pos (show 1 ≤ i by omega))
  change a (i-1) < a i ↔ Nat.gcd m (a i) = 1
  have := arrive hi
  omega

/-- Past this cutoff both the arrival and the next arrival can be
classified. A large value, rather than a large index, suffices. -/
private theorem cutoff {m : ℕ} (hm : 0 < m) (miss : ∀ j, 1 ≤ j → a j ≠ m) :
    ∃ B, ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))) := by
  obtain ⟨n, h⟩ := eventually_large m
  refine ⟨∑ j ∈ Finset.range (n+4), a j, ?_⟩
  intro i hi
  have hi' : n+4 ≤ i := by
    by_contra! hlt
    exact (not_le.mpr hi) (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hlt))
  refine ⟨by omega, classify hm miss (by omega) (h _ (by omega)), ?_,
    classify hm miss (by omega) (h _ (by omega))⟩
  simpa only [Nat.add_sub_cancel] using
    classify hm miss (show 2 ≤ i+1 by omega) (h _ (by omega))

/-- With a missing m, a multiple of m has to be taken by a rising term.
A falling predecessor would share a factor with m, hence with the multiple. -/
private theorem into_multiple {m j : ℕ} (hj : 3 ≤ j)
    (prior : a (j-1-1) < a (j-1) ↔ m.Coprime (a (j-1))) (md : m ∣ a j) :
    m.Coprime (a (j-1)) ∧ 1 < Nat.gcd (a j) (a (j-1)) := by
  have ht := leave (show 2 ≤ j-1 by omega)
  rw [show j-1+1 = j by omega] at ht
  rcases ht with ⟨hup, hs⟩|⟨hd, hs⟩
  · exact ⟨prior.mp hup, hs⟩
  · have : m.Coprime (a (j-1)) := Nat.Coprime.of_dvd_left md hs
    have := prior.mpr this
    omega

/-- The first multiple of ms above q is still below qs. It is coprime to
q as long as s is. This lets the same barrier handle every prime divisor. -/
private theorem marker {m q s : ℕ} (hm : 1 < m) (hs : 1 < s) (hq : q.Prime)
    (hbig : 2*m < q) (hc : q.Coprime s) :
    ∃ d, q < d ∧ d ≤ q + m*s ∧ d < q*s ∧ m ∣ d ∧ s ∣ d ∧ q.Coprime d := by
  have hu : 2 ≤ m*s := by nlinarith
  have hk : q / (m*s) + 1 < q := by
    have h2 := (Nat.mul_le_mul_right (q / (m*s)) hu).trans (Nat.mul_div_le q (m*s))
    omega
  have hcm := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < m)
    (by omega : m < q))
  have hck := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hk)
  have hq' : q + m*s < q*s := by
    have h1 := Nat.mul_lt_mul_of_pos_right hbig (show 0 < s by omega)
    have h2 := Nat.mul_le_mul_left q hs
    nlinarith
  have hd : m*s*(q / (m*s) + 1) ≤ q + m*s := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le q (m*s)) _
  refine ⟨m*s*(q / (m*s) + 1), ?_, hd, hd.trans_lt hq', ?_, ?_,
    (hcm.mul_right hc).mul_right hck⟩
  · have hu' : 0 < m*s := by omega
    have hlt := Nat.mod_lt q hu'
    have he := Nat.div_add_mod q (m*s)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · exact dvd_mul_of_dvd_left (dvd_mul_right m s) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left s m) _

section Omission

variable {m B : ℕ} (hm : 1 < m)
    (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))

include hm cut

/-- A sufficiently large multiple of m has to fall and then rise. -/
private theorem turn {i : ℕ} (hi : B < a i) (hd : m ∣ a i) :
    a i < a (i-1) ∧ a i < a (i+1) := by
  obtain ⟨hi', here, after, _⟩ := cut i hi
  have hdown : a i < a (i-1) := by
    apply (arrive (show 2 ≤ i by omega)).resolve_left
    intro up
    have := (Nat.coprime_self m).mp ((here.mp up).of_dvd_right hd)
    omega
  refine ⟨hdown, after.mpr ?_⟩
  rcases leave (show 2 ≤ i by omega) with ⟨up, _⟩ | ⟨_, hcop⟩
  · omega
  · have hc : (a (i+1)).Coprime (a i) := hcop
    exact hc.symm.of_dvd_left hd

/-- No late multiple of m above an unused q can be coprime to q. -/
private theorem barrier {n q i : ℕ} (hB : B < q)
    (fresh : ∀ j, 1 ≤ j → j < n → a j ≠ q) (hi : i < n) (hq : q < a i)
    (hd : m ∣ a i) (hc : q.Coprime (a i)) : False := by
  have h := turn hm cut (hB.trans hq) hd
  have hi' := (cut i (hB.trans hq)).1
  have hle := greedy (v := q) (show 2 ≤ i by omega) (by omega)
    (fun j hj hji => fresh j hj (by omega)) (Or.inr ⟨h.1, hc⟩)
  omega

/-- Every divisor of a rising term gives a short candidate. -/
private theorem short_jump {n q i s : ℕ} (hB : B < q) (hbig : 2*m < q)
    (hq : q.Prime) (fresh : ∀ j, 1 ≤ j → j < n → a j ≠ q)
    (hi : 2 ≤ i) (hin : i < n) (up : a (i-1) < a i) (hc : q.Coprime (a i))
    (hs : 1 < s) (hd : s ∣ a i) :
    a (i+1) ≤ q + m*s ∧ a (i+1) < q*s := by
  obtain ⟨d, hlo, hle, hlt, md, sd, cd⟩ :=
    marker hm hs hq hbig (hc.of_dvd_right hd)
  have absent : ∀ j, 1 ≤ j → j ≤ i → a j ≠ d := by
    intro j _ hj he
    subst d
    exact barrier hm cut hB fresh (by omega) hlo md cd
  have hb := greedy hi (show 0 < d by omega) absent
    (Or.inl ⟨up, sharing_dvd hs sd hd (a_pos (by omega))⟩)
  exact ⟨hb.trans hle, hb.trans_lt hlt⟩

/-- A large fresh prime cannot divide an earlier term. In particular
its double is still available at the moment the prime arrives. -/
private theorem prime_first {n q : ℕ} (hB : B < q) (hbig : 2*m < q)
    (hq : q.Prime) (fresh : ∀ j, 1 ≤ j → j < n → a j ≠ q) :
    ∀ i, 1 ≤ i → i < n → ¬ q ∣ a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hin hd
    have hle := Nat.le_of_dvd (a_pos hi) hd
    have hx : q < a i := by have := fresh i hi hin; omega
    have hi3 := (cut i (hB.trans hx)).1
    have hprev : 2 ≤ i-1 := by omega
    have hc := hq.coprime_iff_not_dvd.mpr
      (ih (i-1) (by omega) (by omega) (by omega))
    have hl := leave hprev
    rw [show i-1+1 = i by omega] at hl
    rcases hl with ⟨hup, hs⟩ | ⟨hdown, _⟩
    · obtain ⟨r, hr, hrx, hry⟩ := common_prime hs
      have hmul := (hc.of_dvd_right hry).mul_dvd_of_dvd_of_dvd hd hrx
      have hj := (short_jump hm cut hB hbig hq fresh hprev (by omega)
        hup hc hr.one_lt hry).2
      rw [show i-1+1 = i by omega] at hj
      exact (not_le.mpr hj) (Nat.le_of_dvd (a_pos hi) hmul)
    · have hj := greedy hprev hq.pos (fun j hj hjp => fresh j hj (by omega))
        (Or.inr ⟨hdown, hc⟩)
      rw [show i-1+1 = i by omega] at hj
      omega

/-- A large prime entered on a rise is followed by exactly its double. -/
private theorem prime_spike {i : ℕ} (hi : 2 ≤ i) (hB : B < a i) (hbig : 2*m < a i)
    (hp : (a i).Prime) (up : a (i-1) < a i) : a (i+1) = 2*a i := by
  have fresh : ∀ j, 1 ≤ j → j < i → a j ≠ a i := by
    intro j _ hj he
    have := a_injective he
    omega
  have hd : a i ∣ 2*a i := dvd_mul_left _ _
  have unused : ∀ j, 1 ≤ j → j ≤ i → a j ≠ 2*a i := by
    intro j hj hji he
    rcases lt_or_eq_of_le hji with hlt | rfl
    · exact prime_first hm cut hB hbig hp fresh j hj hlt (he.symm ▸ hd)
    · omega
  have hle := greedy hi (show 0 < 2*a i by omega) unused
    (Or.inl ⟨up, sharing_dvd hp.one_lt hd (dvd_refl _) hp.pos⟩)
  have hshare : 1 < Nat.gcd (a (i+1)) (a i) := by have := leave hi; omega
  have hdiv := prime_of_share hp hshare
  apply le_antisymm hle
  by_contra! h
  have he := Nat.eq_of_dvd_of_lt_two_mul
    (ne_of_gt (a_pos (show 1 ≤ i+1 by omega))) hdiv h
  have := a_injective he
  omega

/-- Uniform cap for all terms except actual doubled primes. If the
preceding term is already a spike, its divisor 2 is sufficient. Otherwise
the least factor of a composite predecessor is at most 2t. -/
private theorem cap {n q t : ℕ} (hB : B < q) (hbig : 2*m < q)
    (hq : q.Prime) (fresh : ∀ j, 1 ≤ j → j < n → a j ≠ q)
    (ht : m ≤ t) (hBt : B ≤ t) (htq : q ≤ t*t) :
    ∀ i, 1 ≤ i → i < n → q + 2*m*t < a i → ∃ r : ℕ, r.Prime ∧ a i = 2*r := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hin hx
    have hi3 := (cut i (by omega)).1
    have hi' : 2 ≤ i-1 := by omega
    have hc := hq.coprime_iff_not_dvd.mpr
      (prime_first hm cut hB hbig hq fresh (i-1) (by omega) (by omega))
    have up : a (i-1-1) < a (i-1) := by
      apply (arrive hi').resolve_right
      intro down
      have hj := greedy hi' hq.pos (fun j hj hjp => fresh j hj (by omega))
        (Or.inr ⟨down, hc⟩)
      rw [show i-1+1 = i by omega] at hj
      omega
    have large (s : ℕ) (hs : 1 < s) (hd : s ∣ a (i-1)) : 2*t < s := by
      have hj := (short_jump hm cut hB hbig hq fresh hi' (by omega) up hc hs hd).1
      rw [show i-1+1 = i by omega] at hj
      by_contra! h
      have hmul := Nat.mul_le_mul_left m h
      rw [show m*(2*t) = 2*m*t by ring] at hmul
      omega
    have hy := a_large hi'
    by_cases hp : (a (i-1)).Prime
    · have h2 := large _ hy (dvd_refl _)
      have he := prime_spike hm cut hi' (by omega) (by omega) hp up
      rw [show i-1+1 = i by omega] at he
      exact ⟨a (i-1), hp, he⟩
    exfalso
    by_cases hspike : q + 2*m*t < a (i-1)
    · obtain ⟨r, _, he⟩ := ih (i-1) (by omega) (by omega) (by omega) hspike
      have := large 2 (by decide) (by rw [he]; exact dvd_mul_right _ _)
      omega
    have hmin := Nat.minFac_prime (show a (i-1) ≠ 1 by omega)
    have hlarge := large _ hmin.one_lt (Nat.minFac_dvd (a (i-1)))
    have hsquare := Nat.minFac_sq_le_self (show 0 < a (i-1) by omega) hp
    nlinarith [Nat.mul_le_mul_right t ht, Nat.mul_lt_mul_of_pos_right hlarge
      (show 0 < 2*t by omega), Nat.mul_lt_mul_of_pos_left hlarge hmin.pos]

/-- Suppose a rise x = k*p could rise past a chosen marker. An intermediate
multiple d = m*k*n is unavailable as a choice because it would have to
fall. If d were already used via an external prime r, the still smaller
d−m*r would be a forbidden multiple independent of x. -/
private theorem no_marker_jump {i k p n : ℕ} (hp : p.Prime)
    (hk : 1 < k) (he : a i = k*p) (hi : B < a i)
    (lo : k*p < m*k*n) (high : m*k*n ≤ k*p+p)
    (room : ∀ r : ℕ, r.Prime → r ∣ n → k*p + m*r < m*k*n)
    (rise : a (i-1) < a i) (again : a i < a (i+1))
    (hgap : m*k*n ≤ a (i+1)) : False := by
  obtain ⟨hi3, hc, _, _⟩ := cut i hi
  have hkp : m.Coprime k := (hc.mp rise).of_dvd_right (by rw [he]; exact dvd_mul_right _ _)
  let d := m*k*n
  have md : m ∣ d := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have kd : k ∣ d := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  change d ≤ a (i+1) at hgap
  change k*p < d at lo
  change d ≤ k*p+p at high
  have hB : B < d := by omega
  have earlier : ∃ j, 1 ≤ j ∧ j < i ∧ a j = d := by
    by_contra! h
    have fresh : ∀ j, 1 ≤ j → j ≤ i → a j ≠ d := by
      intro j hj hji hjd
      rcases lt_or_eq_of_le hji with hl|rfl
      · exact h j hj hl hjd
      · omega
    have hle := greedy (show 2 ≤ i by omega) (by omega : 0 < d) fresh
      (Or.inl ⟨rise, sharing_dvd hk kd (by rw [he]; exact dvd_mul_right _ _)
        (a_pos (by omega))⟩)
    have hd : d = a (i+1) := by omega
    have hf := (turn hm cut (i := i+1) (by omega) (hd ▸ md)).1
    rw [Nat.add_sub_cancel] at hf
    omega
  obtain ⟨j, _, hji, hjd⟩ := earlier
  have hj : B < a j := by omega
  obtain ⟨hj3, _, _, prior⟩ := cut j hj
  have mdj : m ∣ a j := by rwa [hjd]
  obtain ⟨hcm, hs⟩ := into_multiple hj3 prior mdj
  obtain ⟨r, hr, hrd, hrz⟩ := common_prime hs
  have fresh : ∀ l, 1 ≤ l → l < i → a l ≠ a i := by
    intro l _ hli hl
    have := a_injective hl
    omega
  have hcr : (a i).Coprime r := by
    apply Nat.coprime_comm.mp
    apply hr.coprime_iff_not_dvd.mpr
    intro hri
    have hle := greedy (show 2 ≤ j-1 by omega) (a_pos (show 1 ≤ i by omega))
      (fun l hl hlj => fresh l hl (by omega))
      (Or.inl ⟨prior.mpr hcm, sharing_dvd hr.one_lt hri hrz (a_pos (by omega))⟩)
    rw [show j-1+1 = j by omega] at hle
    omega
  have hkr : k.Coprime r := hcr.of_dvd_left (by rw [he]; exact dvd_mul_right _ _)
  have hrn : r ∣ n := by
    have hmr : m.Coprime r := hcm.of_dvd_right hrz
    rw [hjd] at hrd
    exact (hmr.mul_left hkr).symm.dvd_of_dvd_mul_left hrd
  have hroom : k*p + m*r < d := room r hr hrn
  have hmrpos := Nat.mul_pos (by omega : 0 < m) hr.pos
  have hleft : k.Coprime (d-m*r) := by
    apply Nat.coprime_of_dvd'
    intro t _ htk htd
    have htn := (Nat.dvd_sub_iff_right (by omega : m*r ≤ d) (htk.trans kd)).mp htd
    have ht := Nat.eq_one_of_dvd_coprimes (hkp.symm.mul_right hkr) htk htn
    rw [ht]
  have hright : p.Coprime (d-m*r) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    have hdif := Nat.dvd_sub hdiv (dvd_mul_left p k)
    have := Nat.le_of_dvd (by omega : 0 < d-m*r-k*p) hdif
    omega
  have hcop : (a i).Coprime (d-m*r) := by rw [he]; exact hleft.mul_left hright
  have hn : ∀ l, 1 ≤ l → l ≤ j-1 → a l ≠ d-m*r := by
    intro l _ hlj hl
    have hmd : m ∣ a l := by rw [hl]; exact Nat.dvd_sub md (dvd_mul_right _ _)
    exact barrier hm cut hi fresh (i := l) (by omega) (by omega) hmd (by rwa [hl])
  have hrd' : r ∣ d-m*r := Nat.dvd_sub (by rwa [hjd] at hrd) (dvd_mul_left _ _)
  have hle := greedy (show 2 ≤ j-1 by omega) (by omega : 0 < d-m*r) hn
    (Or.inl ⟨prior.mpr hcm, sharing_dvd hr.one_lt hrd' hrz (a_pos (by omega))⟩)
  rw [show j-1+1 = j by omega] at hle
  omega

/-- Every sufficiently large product of two comparable primes is forced
to be a peak when the larger prime is -1 modulo twice the omission. -/
theorem product_peak {i p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpbig : 2*m < p)
    (hs : p + 1 < 2*q) (hle : q ≤ p)
    (hmul : 2*m ∣ p+1) (he : a i = q*p) (hi : B < a i) :
    a (i-1) < a i ∧ a (i+1) < a i := by
  obtain ⟨hi3, here, _, _⟩ := cut i hi
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hcoq : q.Coprime m := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have rise := here.mpr (by rw [he]; exact hcoq.symm.mul_right hcop.symm)
  refine ⟨rise, ?_⟩
  have ar := arrive (show 2 ≤ i+1 by omega)
  rw [Nat.add_sub_cancel] at ar
  apply ar.resolve_left
  intro up
  have share : 1 < Nat.gcd (a (i+1)) (a i) := by
    have := leave (show 2 ≤ i by omega)
    omega
  obtain ⟨r, hr, hrd, hrx⟩ := common_prime share
  have hgap := Nat.le_of_dvd (by omega : 0 < a (i+1)-a i) (Nat.dvd_sub hrd hrx)
  rw [he] at hrx
  have hrq : q ≤ r := by
    rcases hr.dvd_mul.mp hrx with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h |>.symm.le
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]; exact hle
  obtain ⟨c,hc⟩ := hmul
  have hd : m*q*(2*c) = q*p + q := by
    calc
      _ = q * (2*m*c) := by ring
      _ = _ := by rw [← hc]; ring
  apply no_marker_jump hm cut hp hq.one_lt he hi (n := 2*c)
    (by omega) (by omega) _ rise up (by omega)
  intro t ht htc
  have hc2 : 2 ≤ c := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*m) (show c ≤ 1 by omega)
    omega
  have htc' : t ≤ c := by
    rcases ht.dvd_mul.mp htc with h2|hdv
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h2).trans hc2
    · exact Nat.le_of_dvd (by omega) hdv
  have := Nat.mul_le_mul_left m htc'
  rw [show 2*m*c = 2*(m*c) by ring] at hc
  omega

/-- An omitted large prime would bound both branches forever. -/
private theorem cover_prime {q : ℕ} (hq : q.Prime) (hB : B < q)
    (hbig : 2*m < q) : ∃ i, 1 ≤ i ∧ a i = q := by
  by_contra! miss
  have fresh (n : ℕ) : ∀ j, 1 ≤ j → j < n → a j ≠ q := fun j hj _ => miss j hj
  obtain ⟨N, hN⟩ := eventually_large (q + 2*m*q)
  have hu : q ≤ q*q := Nat.le_mul_of_pos_left _ hq.pos
  have hh (i : ℕ) (hi : N < i) : 2 ∣ a i := by
    obtain ⟨r, _, hr⟩ := cap hm cut hB hbig hq (fresh (i+1))
      (by omega) (by omega) hu i (by omega) (by omega) (hN i hi)
    rw [hr]
    exact dvd_mul_right _ _
  have hv := leave (show 2 ≤ N+2 by omega)
  have hs := sharing_dvd (by decide : 1 < 2)
    (hh (N+2+1) (by omega)) (hh (N+2) (by omega)) (a_pos (by omega))
  have hc := hq.coprime_iff_not_dvd.mpr
    (prime_first hm cut hB hbig hq (fresh (N+3)) (N+2) (by omega) (by omega))
  have hd := (short_jump hm cut hB hbig hq (fresh (N+3)) (show 2 ≤ N+2 by omega)
    (by omega) (by omega) hc (by decide : 1 < 2) (hh _ (by omega))).1
  have := hN (N+2+1) (by omega)
  have hmul := Nat.mul_le_mul_left (2*m) (show 2 ≤ q from hq.two_le)
  omega

/-- Every even number occurs. A missing one would classify the spike
2q as falling, whereas a large prime q necessarily rises to 2q. -/
private theorem cover_even (v : ℕ) (hv : 1 < v) (dv : 2 ∣ v) :
    ∃ i, 1 ≤ i ∧ a i = v := by
  by_contra! miss
  obtain ⟨C, cutv⟩ := cutoff (by omega : 0 < v) miss
  obtain ⟨q, hqc, hq⟩ := Nat.exists_infinite_primes (C+B+2*m+v+1)
  obtain ⟨i, _, he⟩ := cover_prime hm cut hq (by omega) (by omega)
  obtain ⟨hi3, hhere, after, _⟩ := cutv i (by omega)
  have hu : a (i-1) < a i := hhere.mpr (by
    rw [he]
    exact (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm)
  have hs := prime_spike hm cut (show 2 ≤ i by omega) (by omega) (by omega) (he ▸ hq) hu
  have hc := after.mp (by omega : a i < a (i+1))
  have := Nat.eq_one_of_dvd_coprimes hc dv (by rw [hs]; exact dvd_mul_right _ _)
  omega

/-- Every value coprime to the missing value does occur. If g were
another one that was missed, every sufficiently large even multiple
of g prime to m would have contradictory classifications. -/
private theorem cover_good {g : ℕ} (hg : 0 < g) (hc : m.Coprime g)
    (miss : ∀ j, 1 ≤ j → a j ≠ m) : ∃ i, 1 ≤ i ∧ a i = g := by
  by_contra! missg
  have hodd : m.Coprime 2 := by
    apply Nat.coprime_comm.mp
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨i, hi, he⟩ := cover_even hm cut m hm h
    exact miss i hi he
  obtain ⟨C, cutg⟩ := cutoff hg missg
  let k := B+C+1
  let z := 2*g*(m*k+1)
  have hp : k ≤ z := by
    have h1 : k ≤ m*k := Nat.le_mul_of_pos_left _ (by omega)
    exact (h1.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hgcd : m.Coprime (m*k+1) := by
    apply Nat.coprime_of_dvd'
    intro t _ htm ht
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left htm k)).mpr ht
  have hc' : m.Coprime z := (hodd.mul_right hc).mul_right hgcd
  have hlarge : 1 < z := by
    exact Nat.lt_of_lt_of_le (show 1 < 2*g by omega) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨i, _, he⟩ := cover_even hm cut z hlarge
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  unfold k at hp
  have hup := (cut i (by omega)).2.1.mpr (by rwa [he])
  have hgc := (cutg i (by omega)).2.1.mp hup
  rw [he] at hgc
  have hg1 := Nat.eq_one_of_dvd_coprimes hgc (dvd_refl g)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  exact missg 1 le_rfl (a_one.trans hg1.symm)

/-- Missing m forces all products q*p in the indicated rows to occur,
and to have a strict drop immediately afterwards. -/
theorem rows (miss : ∀ j, 1 ≤ j → a j ≠ m) :
    ∀ p : ℕ, p.Prime → B+2*m < p → 2*m ∣ p+1 →
      ∀ q : ℕ, q.Prime → p+1 < 2*q → q ≤ p →
      ∃ i, 3 ≤ i ∧ a i = q*p ∧ a (i-1) < a i ∧ a (i+1) < a i := by
  intro p hp hlarge hcong q hq hnear hle
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hcoq : q.Coprime m := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨i, _, he⟩ := cover_good hm cut (Nat.mul_pos hq.pos hp.pos)
    (hcoq.symm.mul_right hcop.symm) miss
  have hi : B < a i := he ▸ (lt_of_lt_of_le (by omega : B < p)
    (Nat.le_mul_of_pos_left p hq.pos))
  exact ⟨i, (cut i hi).1, he, product_peak hm cut hp hq (by omega) hnear hle hcong he hi⟩

end Omission

open scoped Classical

/-- For every sufficiently large prime p, strictly fewer than p divided
by four times its bit length of the products in the indicated row are
strict local maxima. This hypothesis only concerns the actual sequence. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
    4 * (Nat.log 2 p + 1) * (((Finset.Icc 1 p).filter (fun q =>
      q.Prime ∧ p+1 < 2*q ∧
        ∃ i : ℕ, 3 ≤ i ∧ a i = q*p ∧ a (i-1) < a i ∧ a (i+1) < a i)).card) < p

/-- An elementary count of primes in the upper half. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B < p →
    p ≤ 4 * (Nat.log 2 p + 1) * (((Finset.Icc 1 p).filter (fun q =>
      q.Prime ∧ p+1 < 2*q)).card)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387231_c2.main := by
  rintro ⟨C, few⟩ ⟨D, many⟩
  refine ⟨fun _ hn => a_pos hn, a_injective.injOn, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  change ∃ i : ℕ, 1 ≤ i ∧ a i = m
  by_contra! miss
  have hm' : 1 < m := by have := miss 1 le_rfl; rw [a_one] at this; omega
  obtain ⟨B, cut⟩ := cutoff hm miss
  have : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨p, hlarge, hp, hc⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 2*m) (a := -1) (by simp) (B+2*m+C+D)
  have hmulp : 2*m ∣ p+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [hc]
  apply (not_le_of_gt (few p (by omega) hp))
  refine (many p (by omega)).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro q hq
  obtain ⟨hr, hqp, hnear⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hr, hqp, hnear, rows hm' cut miss p hp
    (by omega) hmulp q hqp hnear (Finset.mem_Icc.mp hr).2⟩

end OMA.R_oeis_a387231_c2_R2
