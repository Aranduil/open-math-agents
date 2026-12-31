import OMAStatements.S_oeis_a387231_c2

-- Credit: @Tina-Sprant
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403164 (our cutoff and prime lemmas)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404618 (our shifted marker and forced peaks)

/-!
# A387231 via delayed multiples

Fix an omitted m. Eventually rises correspond to numbers coprime to m.
Call a number delayed if it is still unused when a rise following a fall
has already reached some specified height above it. We count the delayed
products d = k*r*t up to 2*T², with k supported on exactly the primes
of m, and external primes T/2^n ≤ r ≤ t. The height required is d+9*r/4.

Use TWO test numbers, d+r and d+2*r. The sieve H3 rules out unexpected
large prime factors, while H4 classifies the exceptional delays. The
greedy rule forces distinct earlier values below d, themselves delayed
products at level n+n/2. The double count and H2 give a bound independent
of the initial slope by descending induction on the slope. The final
contradiction comes from H1 and the forced peaks on rows of prime pairs.

This global argument does not assume a pointwise bound on local maxima
or on short runs. It uses finite integer inequalities throughout.
The fresh-prime argument builds on the sources below and @HoganV's
notes. Delayed products were also discussed by @sunidhiashtekar on
the Left to Solve wiki. For the analogy of a prime controlling a crossing
in the EKG sequence see Hofman and Pilipczuk, JIS 11 (2008), Lemma 4.1.
-/

namespace OMA.R_oeis_a387231_c2_R3

open OMA.S_oeis_a387231_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcd7669c698799b3fae55970032d646c411dced8/reductions/oeis-a387231.R1.lean#L16-L388 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L33-L246 (via LTS Wiki)
-- Sequence lemmas adapted from the cited reductions.
theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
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

theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)

theorem a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [show k + 3 = (k + 1) + 2 by omega, a_head (k + 1), terms_succ k]
  rfl

theorem second_at (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => exact a_one.symm
  | succ k =>
      rw [terms_succ, getD_one_cons]
      exact (a_head k).symm

theorem head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k =>
      change next (terms k) ∈ next (terms k) :: terms k
      simp

theorem mem_terms (k m : ℕ) :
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

theorem sharing_dvd {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hypos : 0 < y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hypos) (Nat.dvd_gcd hx hy))

theorem next_spec (l : List ℕ) (hx : 1 < l.headD 0)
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

theorem history (k : ℕ) : 1 ∈ terms k ∧ 1 < (terms k).headD 0 ∧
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
theorem step {n : ℕ} (hn : 3 ≤ n) :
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

theorem a_large {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a_head]
  exact (history k).2.1

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h : n = 1
  · rw [h, a_one]
    decide
  · exact lt_trans zero_lt_one (a_large (by omega : 2 ≤ n))

theorem a_injective : Function.Injective a := by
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

theorem eventually_large (m : ℕ) : ∃ N : ℕ, ∀ n > N, m < a n := by
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage a_injective.injOn).bddAbove
  refine ⟨N, ?_⟩
  intro n hn
  by_contra! h
  exact (not_le_of_gt hn) (hN (show n ∈ a ⁻¹' Set.Iic m from h))

theorem common_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  let p := (Nat.gcd x y).minFac
  have hp := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, Nat.minFac_prime (by omega), hp.trans (Nat.gcd_dvd_left _ _),
    hp.trans (Nat.gcd_dvd_right _ _)⟩

theorem prime_of_share {q y : ℕ} (hq : q.Prime) (h : 1 < Nat.gcd y q) : q ∣ y := by
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right y q) with he | he
  · omega
  · simpa only [he] using Nat.gcd_dvd_left y q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L407-L424 (via LTS Wiki)
theorem arrive {i : ℕ} (hi : 2 ≤ i) :
    a (i-1) < a i ∨ a i < a (i-1) := by
  have h : a (i-1) ≠ a i := fun e => by have := a_injective e; omega
  omega

theorem leave {i : ℕ} (hi : 2 ≤ i) :
    (a (i-1) < a i ∧ 1 < Nat.gcd (a (i+1)) (a i)) ∨
    (a i < a (i-1) ∧ Nat.gcd (a (i+1)) (a i) = 1) := by
  have h := (step (show 3 ≤ i+1 by omega)).2.1
  rwa [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h

theorem greedy {i v : ℕ} (hi : 2 ≤ i) (hv : 0 < v)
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
theorem classify {m : ℕ} (hm : 0 < m)
    (miss : ∀ j, 1 ≤ j → a j ≠ m) {i : ℕ} (hi : 2 ≤ i) (h : m < a (i+1)) :
    a (i-1) < a i ↔ m.Coprime (a i) := by
  have avoid := greedy (v := m) hi hm (fun j hj _ => miss j hj)
  have hp := Nat.gcd_pos_of_pos_right m (a_pos (show 1 ≤ i by omega))
  change a (i-1) < a i ↔ Nat.gcd m (a i) = 1
  have := arrive hi
  omega

/-- Past this cutoff both the arrival and the next arrival can be
classified. A large value, rather than a large index, suffices. -/
theorem cutoff {m : ℕ} (hm : 0 < m) (miss : ∀ j, 1 ≤ j → a j ≠ m) :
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
theorem into_multiple {m j : ℕ} (hj : 3 ≤ j)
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
theorem marker {m q s : ℕ} (hm : 1 < m) (hs : 1 < s) (hq : q.Prime)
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
theorem turn {i : ℕ} (hi : B < a i) (hd : m ∣ a i) :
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
theorem barrier {n q i : ℕ} (hB : B < q)
    (fresh : ∀ j, 1 ≤ j → j < n → a j ≠ q) (hi : i < n) (hq : q < a i)
    (hd : m ∣ a i) (hc : q.Coprime (a i)) : False := by
  have h := turn hm cut (hB.trans hq) hd
  have hi' := (cut i (hB.trans hq)).1
  have hle := greedy (v := q) (show 2 ≤ i by omega) (by omega)
    (fun j hj hji => fresh j hj (by omega)) (Or.inr ⟨h.1, hc⟩)
  omega

/-- Every divisor of a rising term gives a short candidate. -/
theorem short_jump {n q i s : ℕ} (hB : B < q) (hbig : 2*m < q)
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
theorem prime_first {n q : ℕ} (hB : B < q) (hbig : 2*m < q)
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
theorem prime_spike {i : ℕ} (hi : 2 ≤ i) (hB : B < a i) (hbig : 2*m < a i)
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
theorem cap {n q t : ℕ} (hB : B < q) (hbig : 2*m < q)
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
theorem no_marker_jump {i k p n : ℕ} (hp : p.Prime)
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
theorem cover_prime {q : ℕ} (hq : q.Prime) (hB : B < q)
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
theorem cover_even (v : ℕ) (hv : 1 < v) (dv : 2 ∣ v) :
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
theorem cover_good {g : ℕ} (hg : 0 < g) (hc : m.Coprime g)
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

open Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
/-- Use each predecessor or successor charge only once. -/
private theorem account (E F G : Finset ℕ) :
    ∃ P : Finset ℕ, P.card ≤ 3*E.card+F.card+G.card ∧ E ⊆ P ∧ F ⊆ P ∧
      (∀ i : ℕ, a (i+1) ∈ E ∨ a (i+1) ∈ G → a i ∈ P) ∧
      (∀ i : ℕ, a i ∈ E → a (i+1) ∈ P) := by
  let b := fun y => a (Function.invFun a y-1)
  let c := fun y => a (Function.invFun a y+1)
  let X := E ∪ F
  let Y := (E ∪ G).image b
  let Z := E.image c
  have h : Function.LeftInverse (Function.invFun a) a := Function.leftInverse_invFun a_injective
  refine ⟨X ∪ Y ∪ Z,?_,?_,?_,?_,?_⟩
  · have h1 : X.card ≤ E.card + F.card := card_union_le _ _
    have h2 : Y.card ≤ E.card + G.card := card_image_le.trans (card_union_le _ _)
    have h3 : Z.card ≤ E.card := card_image_le
    have h4 := card_union_le X Y
    have h5 := card_union_le (X ∪ Y) Z
    omega
  · exact (subset_union_left).trans ((subset_union_left).trans subset_union_left)
  · exact (subset_union_right).trans ((subset_union_left).trans subset_union_left)
  · intro i q
    apply mem_union_left
    apply mem_union_right
    exact mem_image.mpr ⟨a (i+1),mem_union.mpr q,by simp only [b,h _,Nat.add_sub_cancel]⟩
  · intro i q
    exact mem_union_right _ (mem_image.mpr ⟨a i,q,by simp only [c,h _]⟩)

set_option maxHeartbeats 1800000 in
private lemma common_factor {m : ℕ} (hm : 1< m) (odd : m.Coprime 2) :
    ∃ q, Nat.Prime q ∧ 3≤q ∧ q∣m := by
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have q2 : q≠2 := by
    intro e
    subst q
    have := Nat.eq_one_of_dvd_coprimes odd qd (dvd_refl _)
    omega
  exact ⟨q,hq,by have := hq.two_le;omega,qd⟩

set_option maxHeartbeats 1800000 in
private lemma shared_both {m r k y p s t : ℕ}
    (supp : ∀ q : ℕ, q.Prime → (q∣k ↔ q∣m))
    (ps : s.Prime) (pt : t.Prime) (st : s≤t) (yy : y=k*s*t)
    (pp : p.Prime) (dp : p∣y) (np : ¬p∣m) (bound : p≤r) : s≤r ∧ (p=s ∨ p=t) := by
  have opt : p=s ∨ p=t := by
    rw [yy] at dp
    rcases pp.dvd_mul.mp dp with h|v
    · rcases pp.dvd_mul.mp h with i|j
      · exact (np ((supp p pp).mp i)).elim
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pp ps).mp j)
    exact .inr ((Nat.prime_dvd_prime_iff_eq pp pt).mp v)
  exact ⟨by omega,opt⟩

set_option maxHeartbeats 1800000 in
private lemma full_gap {m r x y k s t c u v : ℕ}
    (hm : 1< m) (odd : m.Coprime 2)
    (s1 : ∀ q : ℕ, q.Prime → (q∣k ↔ q∣m)) (x1 : x=k*s*t)
    (s2 : ∀ q : ℕ, q.Prime → (q∣c ↔ q∣m)) (x2 : y=c*u*v)
    (pr : r.Prime) (nr : ¬r∣m) (rx : r∣x) (ry : r∣y) (yx : y<x) :
    y+3*r≤x := by
  obtain ⟨q,pq,q3,qd⟩ := common_factor hm odd
  have qx : q∣x := by rw [x1];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((s1 q pq).mpr qd) _) _
  have qy : q∣y := by rw [x2];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((s2 q pq).mpr qd) _) _
  have co := pr.coprime_iff_not_dvd.mpr (show ¬ r∣q from fun h => nr (h.trans qd))
  have h := Nat.le_of_dvd (show 0<x-y by omega)
    (co.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub rx ry) (Nat.dvd_sub qx qy))
  have g := Nat.mul_le_mul_left r q3
  omega

set_option maxHeartbeats 1800000 in
/-- A previous rise out of a fall, near the current output. Any small
prime of an upward predecessor supplies such a rise via a full multiple. -/
private theorem recent {m B i r p : ℕ} (hm : 1< m) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))
    (large : B+r < a i) (hi : 3 ≤ i) (up : a (i-1)<a i)
    (hp : p.Prime) (pd : p∣a (i-1)) (sp : 16*(m*p)≤r) :
    ∃ k, 3≤k ∧ k≤ i ∧ a (k-1)<a (k-2) ∧ a (k-1)<a k ∧
      16*a i≤16*a k+r := by
  rcases arrive (show 2≤ i-1 by omega) with uu|du
  · let f := m*p*((a i-1)/(m*p))
    have mp : 0< m*p := Nat.mul_pos (by omega) hp.pos
    have lo : a i≤f+m*p := by
      have d := Nat.div_add_mod (a i-1) (m*p)
      have e := Nat.mod_lt (a i-1) mp
      unfold f
      omega
    have lt : f<a i := by
      have d : f≤a i-1 := Nat.mul_div_le _ _
      omega
    have prev : ∃ j, 1≤j ∧ j< i ∧ a j=f := by
      by_contra! no
      have h := greedy (show 2≤ i-1 by omega) (show 0<f by omega)
        (fun j hj hji => no j hj (by omega))
        (Or.inl ⟨uu,sharing_dvd hp.one_lt
          (show p∣f from dvd_mul_of_dvd_left (dvd_mul_left _ _) _) pd (a_pos (by omega))⟩)
      rw [show i-1+1=i by omega] at h
      omega
    obtain ⟨j,_,ji,ej⟩ := prev
    have hb : B<a j := by omega
    have md : m∣a j := by rw [ej]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    obtain ⟨l,v⟩ := turn hm cut hb md
    have jj := (cut j hb).1
    exact ⟨j+1,by omega,by omega,by simpa only [Nat.add_sub_cancel,show j+1-2=j-1 by omega] using l,
      by simpa only [Nat.add_sub_cancel] using v,by omega⟩
  · exact ⟨i,hi,le_rfl,by rwa [show i-2=i-1-1 by omega],up,by omega⟩

set_option maxHeartbeats 1800000 in
private theorem good_mark {m r k t j d : ℕ} (o : m.Coprime 2)
    (full : ∀ q : ℕ, q.Prime → (q∣k ↔ q∣m)) (h : d=k*r*t)
    (pr : r.Prime) (nr : ¬r∣m) (low : 1≤j) (hi : j≤2) :
    m.Coprime (d+j*r) := by
  by_contra bad
  have g : 1<Nat.gcd m (d+j*r) := by
    have mp : 0< m := by
      have hm : m≠0 := by intro he;rw [he] at nr;exact nr (dvd_zero r)
      omega
    have := Nat.gcd_pos_of_pos_left (d+j*r) mp
    unfold Nat.Coprime at bad
    omega
  obtain ⟨p,pp,pm,pz⟩ := common_prime g
  have pd : p∣d := by rw [h];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((full p pp).mpr pm) _) _
  rcases pp.dvd_mul.mp ((Nat.dvd_add_iff_right pd).mpr pz) with pj|rr
  · have dj : j∣2 := by
      rcases (by omega : j=1 ∨ j=2) with e|e <;> simp [e]
    have := Nat.eq_one_of_dvd_coprimes o pm (pj.trans dj)
    exact pp.ne_one this
  · rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp rr] at pm
    exact nr pm

set_option maxHeartbeats 1800000 in
private theorem upper_pair {T d k r t : ℕ} (kp : 0<k) (rle : r≤t)
    (eq : d=k*r*t) (cap : d≤4*T^2) : r≤2*T := by
  have lo := Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left r kp)
  nlinarith only [lo,eq,cap,Nat.mul_le_mul_right r rle]

set_option maxHeartbeats 1800000 in
private theorem clean_mark {n A T k r t j d : ℕ} {F : Finset ℕ}
    (sieve : ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
        0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
        (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ F) (large : (4*2^n+2)*2^(n+n/2)+2≤A)
    (tp : 0<T) (kp : 0<k) (hr : r.Prime) (ht : t.Prime) (rle : r≤t)
    (rs : T≤2^n*r) (eq : d=k*r*t) (cap : d≤4*T^2)
    (low : 1≤j) (hi : j≤2) (out : d∉F) :
    ∀ p : ℕ, p.Prime → p∣d+j*r → T≤2^(n+n/2)*p → p=r := by
  intro p pp pz big
  rw [show d+j*r=r*(k*t+j) by rw [eq]; ring] at pz
  rcases pp.dvd_mul.mp pz with h|h
  · exact (Nat.prime_dvd_prime_iff_eq pp hr).mp h
  exfalso
  obtain ⟨v,e⟩ := h
  have vp : 0<v := by
    have : 0<k*t+j := by omega
    rw [e] at this
    exact Nat.pos_of_mul_pos_left this
  have ar : r≤A*T := by
    have a2 : 2≤A := by omega
    exact (upper_pair kp rle eq cap).trans (Nat.mul_le_mul_right T a2)
  have kt : k*t≤4*2^n*T := by
    apply Nat.le_of_mul_le_mul_right _ tp
    nlinarith only [Nat.mul_le_mul_left (k*t) rs,Nat.mul_le_mul_left (2^n) cap,
      congrArg (fun b => 2^n*b) eq]
  have ao : 4*2^n≤A := by
    have := Nat.le_mul_of_pos_right (4*2^n+2) (show 0<2^(n+n/2) by positivity)
    omega
  have at' : t≤A*T :=
    ((Nat.le_mul_of_pos_left _ kp).trans kt).trans (Nat.mul_le_mul_right T ao)
  have bv : v≤A := by
    apply Nat.le_of_mul_le_mul_right _ tp
    have kk : k*t+j≤(4*2^n+2)*T := by nlinarith only [kt,hi,tp]
    nlinarith only [Nat.mul_le_mul_left v big,Nat.mul_le_mul_left (2^(n+n/2)) kk,
      congrArg (fun b => 2^(n+n/2)*b) e, Nat.mul_le_mul_right T large]
  have bk : k≤A := by
    have u := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show n≤n+n/2 by omega)
    have s : T≤2^(n+n/2)*t := rs.trans (Nat.mul_le_mul u rle)
    apply Nat.le_of_mul_le_mul_right _ tp
    have a1 : (4*2^n)*2^(n+n/2)≤A :=
      (Nat.mul_le_mul_right (2^(n+n/2)) (Nat.le_add_right (4*2^n) 2)).trans (by omega)
    nlinarith only [Nat.mul_le_mul_left k s, Nat.mul_le_mul_left (2^(n+n/2)) kt,
      Nat.mul_le_mul_right T a1]
  exact out (by rw [eq];exact sieve r t p k k v j hr ht pp ar at' kp bk kp bk vp bv (by omega) (by omega) (Or.inl (by rwa [mul_comm v p])))

set_option maxHeartbeats 1800000 in
private theorem get_recent {m B n T r d i : ℕ}
    (hm : 1< m) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) (hi : 3≤ i) (up : a (i-1)<a i)
    (large : B+r<a i) (rd : r∣d) (pr : r.Prime)
    (less : d<a i) (fresh : ∀ j : ℕ, 1≤j → j< i → a j≠d)
    (dp : 0<d) (rs : T≤2^n*r) (big : 16*m*2^n≤2^(n+n/2))
    (clean : ∀ p : ℕ, p.Prime → p∣a i → T≤2^(n+n/2)*p → p=r) :
    ∃ k, 3≤k ∧ k≤ i ∧ a (k-1)<a (k-2) ∧ a (k-1)<a k ∧
      16*a i≤16*a k+r := by
  rcases leave (show 2≤ i-1 by omega) with ⟨uu,h⟩|⟨du,_⟩
  · rw [show i-1+1=i by omega] at h
    obtain ⟨p,pp,pi,pj⟩ := common_prime h
    have sp : 2^(n+n/2)*p<T := by
      by_contra! no
      obtain rfl := clean p pp pi no
      have e := greedy (show 2≤ i-1 by omega) dp
        (fun j hj hj' => fresh j hj (by omega))
        (Or.inl ⟨uu,sharing_dvd pp.one_lt rd pj (a_pos (by omega))⟩)
      rw [show i-1+1=i by omega] at e
      omega
    refine recent hm cut large hi up pp pj ?_
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^n by positivity)
    nlinarith only [Nat.mul_le_mul_right p big,sp,rs]
  · exact ⟨i,hi,le_rfl,by rwa [show i-2=i-1-1 by omega],up,by omega⟩

set_option maxHeartbeats 1800000 in
private lemma delay_arith {n T r y z h : ℕ}
    (rs : T≤2^n*r) (time : 16*z≤16*h+r) (sep : y+r≤z) :
    2^(n+7)*y+T≤2^(n+7)*h := by
  have g : 128*y+r≤128*h := by omega
  rw [pow_add]
  norm_num
  nlinarith only [rs,Nat.mul_le_mul_left (2^n) g]

set_option maxHeartbeats 1800000 in
private lemma late_spread {n T r z h : ℕ}
    (rs : T≤2^n*r) (time : 4*z+r≤4*h) : 2^(n+7)*z+T≤2^(n+7)*h := by
  have g : 128*z+r≤128*h := by omega
  rw [pow_add]
  norm_num
  nlinarith only [rs,Nat.mul_le_mul_left (2^n) g]

set_option maxHeartbeats 1800000 in
private lemma no_good {m k s t z : ℕ} (hm : 1< m)
    (full : ∀ p : ℕ, p.Prime → (p∣k ↔ p∣m)) (sz : z=k*s*t)
    (good : m.Coprime z) : False := by
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have dz : q∣z := by
    rw [sz];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((full q pq).mpr qd) _) _
  exact pq.ne_one (Nat.eq_one_of_dvd_coprimes good qd dz)

set_option maxHeartbeats 1800000 in
private lemma fresh_after {i k : ℕ} (ki : k≤ i) :
    ∀ j : ℕ, 1≤j → j≤k → a j ≠ a (i+1) := by
  intro j _ jk je
  have := a_injective je
  omega

set_option maxHeartbeats 1800000 in
private theorem shifted_test {m B n T d j r t c u : ℕ}
    {E P : Finset ℕ} {G : ℕ → Finset ℕ}
    (hm : 1< m) (odd : m.Coprime 2) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))
    (spec : ∀ n d : ℕ, d ∈ G n ↔ d ≤ 2*T^2 ∧
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d)) (charge : ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t)
    (small : 16*m*2^n≤2^(n+n/2))
    (inc : E ⊆ P) (prev : ∀ i : ℕ, a (i+1) ∈ E ∨ a (i+1) ∈ G (n+n/2) → a i ∈ P)
    (ct : 0<c) (full : ∀ p : ℕ, p.Prime → (p∣c ↔ p∣m)) (pd : d=c*r*t)
    (pr : r.Prime) (nr : ¬r∣m) (rt : r≤t) (ts : T≤2^n*r)
    (large : B<d) (cap : d≤2*T^2) (j1 : 1≤j) (j2 : j≤2)
    (clean : ∀ p : ℕ, p.Prime → p∣d+j*r → T≤2^(n+n/2)*p → p=r)
    (u3 : 3≤u) (u1 : a (u-1)<a (u-2)) (u2 : a (u-1)<a u)
    (time : 4*d+9*r≤4*a u) (fresh : ∀ i : ℕ, 1≤ i → i≤u → a i≠d)
    (zmax : d+j*r≤4*T^2) :
    d+j*r∈P := by
  let z := d+j*r
  have dp : 0<d := by omega
  have rp := pr.pos
  have jg := Nat.mul_le_mul_right r j1
  have jh := Nat.mul_le_mul_right r j2
  have high : 4*z+r≤4*a u := by unfold z;omega
  have lt : z<a u := by omega
  have dz : d+r≤z := by unfold z;omega
  have zr : r∣z := by unfold z; rw [pd];exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _)
  have rd : r∣d := by rw [pd];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have good : m.Coprime z := good_mark odd full pd pr nr j1 j2
  have bounded := upper_pair ct rt pd (show d≤4*T^2 by omega)
  change z∈P
  by_cases ce : z∈E
  · exact inc ce
  have used : ∃ i, 1≤ i ∧ i<u ∧ a i=z := by
    by_contra! ne
    have free : ∀ i, 1≤ i → i≤u → a i ≠ z := by
      intro i ip iu
      rcases iu.eq_or_lt with e|l
      · subst i;omega
      · exact ne i ip l
    rcases charge z r u (by omega) (by omega) pr bounded nr zr u3 u1 u2 (late_spread ts high) free with
      e|⟨k,s,t,_,sup,_,_,_,_,_,_,eq⟩
    · exact ce e
    exact no_good hm sup eq good
  obtain ⟨i,_,iu,iz⟩ := used
  have za : B+r<a i := by omega
  have gi : m.Coprime (a i) := by rwa [iz]
  obtain ⟨i3,up0,_,_⟩ := cut i (by omega)
  have up := up0.mpr gi
  have f0 (w : ℕ) (wp : 1≤w) (wi : w≤ i) := fresh w wp (by omega)
  have fresh0 (w : ℕ) (wp : 1≤w) (wi : w< i) := fresh w wp (by omega)
  have yl : a (i+1)<d := lt_of_le_of_ne
    (greedy (by omega) dp f0 (.inl ⟨up,sharing_dvd pr.one_lt rd (by rwa [iz]) (by omega)⟩))
    (fresh _ (by omega) (by omega))
  obtain ⟨w,w3,wi,w1,w2,wt⟩ := get_recent hm cut i3 up za rd pr
    (by omega) fresh0 dp ts small (by rwa [iz])
  have sh : 1<Nat.gcd (a (i+1)) (a i) := by
    rcases leave (show 2≤ i by omega) with hh|hh
    · exact hh.2
    · omega
  obtain ⟨p,pp,py,pz⟩ := common_prime sh
  have np : ¬p∣m := fun e => pp.ne_one (Nat.eq_one_of_dvd_coprimes gi e pz)
  have pb : p≤2*T := by
    by_cases test : T≤2^(n+n/2)*p
    · have eq := clean p pp (by rwa [iz] at pz) test
      omega
    have := Nat.le_mul_of_pos_left p (show 0<2^(n+n/2) by positivity)
    omega
  have delay := delay_arith ts wt (show a (i+1)+r≤a i by omega)
  rw [←iz]
  apply prev
  rcases charge (a (i+1)) p w (a_pos (by omega)) (by omega) pp pb np py w3 w1 w2
      delay (fresh_after wi) with
    ok|⟨k,s,t',kp,sup,ps,pt,ns,nt,st,lower,eq⟩
  · exact .inl ok
  have ex := (shared_both sup ps pt st eq pp py np le_rfl).2
  have he : p=r := by
    apply clean p pp (by rwa [iz] at pz)
    exact lower.trans (Nat.mul_le_mul_left _ (by omega))
  have l := full_gap hm odd full pd sup eq pr nr rd (by rwa [←he])
  exact .inr ((spec _ _).mpr ⟨by omega,k,s,t',w,kp,sup,ps,pt,ns,nt,st,lower,eq,
    w3,w1,w2,by have := l yl; omega,fresh_after wi⟩)

set_option maxHeartbeats 1800000 in
/-- Two different delayed products give disjoint tests. The prime r is
identified by its size and the sieve. The remaining collision would
give two full coefficients differing by one. -/
private theorem double_test {m B n T A : ℕ}
    {E F : Finset ℕ} {G : ℕ → Finset ℕ}
    (hm : 1< m) (odd : m.Coprime 2) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))
    (spec : ∀ n d : ℕ, d ∈ G n ↔ d ≤ 2*T^2 ∧
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d)) (charge : ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t) (sieve : ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
        0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
        (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ F)
    (small : 16*m*2^n≤2^(n+n/2)) (large : (4*2^n+2)*2^(n+n/2)+2≤A)
    (tp : 2≤T) (top : 2^n*B<T) :
    2*(G n).card ≤ (G (n+n/2)).card + 3*E.card + 3*F.card := by
  obtain ⟨P,sz,inc,_,prev,_⟩ := account E F (G (n+n/2))
  let D := G n \ F
  have hx (d : ℕ) (hd : d∈D) :
      ∃ r, Nat.Prime r ∧ ¬r∣m ∧ r∣d ∧ T≤2^(n+n/2)*r ∧
       (∃ k t, (∀ p : ℕ, p.Prime → (p∣k ↔ p∣m)) ∧ d=k*r*t) ∧
       ∀ j : ℕ, 1≤j → j≤2 → d+j*r∈P ∧
         ∀ p : ℕ, p.Prime → p∣d+j*r → T≤2^(n+n/2)*p → p=r := by
    obtain ⟨h,out⟩ := mem_sdiff.mp hd
    obtain ⟨cap,k,r,t,u,kp,sup,pr,pt,nr,_,rt,rs,eq,hu,hl,hr,tm,fr⟩ := (spec n d).mp h
    have hi : d≤4*T^2 := by omega
    have lt : B<r := lt_of_mul_lt_mul_left (top.trans_le rs) (Nat.zero_le _)
    have rd : r∣d := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have dp : 0<d := by rw [eq];exact Nat.mul_pos (Nat.mul_pos kp pr.pos) pt.pos
    have lg := lt.trans_le (Nat.le_of_dvd dp rd)
    have rc : T≤2^(n+n/2)*r := rs.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    refine ⟨r,pr,nr,rd,rc,⟨k,t,sup,eq⟩,?_⟩
    intro j jl jr
    have clean := clean_mark sieve large (by omega) kp pr pt rt rs eq hi jl jr out
    have zmax : d+j*r≤4*T^2 := by
      nlinarith only [cap,Nat.mul_le_mul jr (upper_pair kp rt eq hi),tp]
    exact ⟨shifted_test hm odd cut spec charge small inc prev kp sup eq pr nr rt rs lg
      cap jl jr clean hu hl hr tm fr zmax,clean⟩
  choose! r prop using hx
  have sep {d e : ℕ} (hd : d∈D) (he : e∈D) (eq : r d=r e) (lt : d<e) :
      d+3*r d≤e := by
    obtain ⟨pd,nd,rd,_,⟨k,t,sk,dk⟩,_⟩ := prop d hd
    obtain ⟨_,_,re,_,⟨l,v,sl,el⟩,_⟩ := prop e he
    exact full_gap hm odd sl el sk dk pd nd (by rwa [eq]) rd lt
  let f : ℕ × ℕ → ℕ := fun v => v.1+v.2*r v.1
  have send : Set.MapsTo f (↑(D ×ˢ Icc 1 2) : Set (ℕ × ℕ)) ↑P := by
    rintro ⟨d,j⟩ h
    obtain ⟨hd,hj⟩ := mem_product.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    exact ((prop d hd).2.2.2.2.2 j l u).1
  have inj : Set.InjOn f (↑(D ×ˢ Icc 1 2) : Set (ℕ × ℕ)) := by
    rintro ⟨d,j⟩ hdj ⟨e,l⟩ hel h
    obtain ⟨hd,hj⟩ := mem_product.mp hdj
    obtain ⟨he,hl⟩ := mem_product.mp hel
    obtain ⟨j1,j2⟩ := mem_Icc.mp hj
    obtain ⟨l1,l2⟩ := mem_Icc.mp hl
    change d+j*r d=e+l*r e at h
    obtain ⟨pd,_,rd,szd,_⟩ := prop d hd
    obtain ⟨_,_,_,_,_,te⟩ := prop e he
    have same : r d=r e := (te l l1 l2).2 (r d) pd
      (by rw [←h]; exact dvd_add rd (dvd_mul_left _ _)) szd
    rw [←same] at h
    change 1≤j at j1
    change j≤2 at j2
    change 1≤l at l1
    change l≤2 at l2
    have dp : 0<r d := pd.pos
    have jx := Nat.mul_le_mul_right (r d) j2
    have lx := Nat.mul_le_mul_right (r d) l2
    rcases lt_trichotomy d e with lt|eq|gt
    · have : d+3*r d≤e := sep (d:=d) (e:=e) hd he same lt
      omega
    · have jl : j=l := Nat.mul_right_cancel dp (by omega : j*r d=l*r d)
      rw [eq,jl]
    · have g : e+3*r e≤d := sep (d:=e) (e:=d) he hd same.symm gt
      rw [←same] at g
      omega
  have bound := card_le_card_of_injOn f send inj
  rw [card_product,show (Icc 1 2 : Finset ℕ).card=2 by decide] at bound
  have uni : D.card+(G n ∩ F).card=(G n).card := card_sdiff_add_card_inter _ _
  have inter : (G n ∩ F).card≤F.card := card_le_card inter_subset_right
  omega

set_option maxHeartbeats 1800000 in
private theorem far_apart {m B n T p v w i : ℕ} {E : Finset ℕ}
    (hm : 1< m) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) (charge : ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t)
    (hi : 3≤ i) (up : a (i-1-1)<a (i-1))
    (big : B<T) (pr : p.Prime) (lb : T≤p) (ub : p≤2*T) (wp : 0<w)
    (gap : w+m<v) (eq : a i=p*v) (e : a (i-1)=p*w)
    (cap : a i≤2*T^2) : a (i-1)∈E := by
  let b := m*(w/m+1)
  have mp : 0< m := by omega
  have bl : w<b := Nat.lt_mul_div_succ _ mp
  have bu : b<v := by unfold b; nlinarith only [Nat.mul_div_le w m,gap]
  have pp := pr.pos
  have lo : a (i-1)+p≤p*b := by
    rw [e,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ bl
  have ht : p*b<a i := by rw [eq]; exact Nat.mul_lt_mul_of_pos_left bu pp
  have pd : p∣a (i-1) := ⟨w,e⟩
  have visit : ∃ j, 1≤j ∧ j≤ i-1 ∧ a j=p*b := by
    by_contra! no
    have h := greedy (show 2≤ i-1 by omega) (show 0<p*b by omega) no
      (.inl ⟨up,sharing_dvd pr.one_lt (dvd_mul_right _ _) pd (a_pos (by omega))⟩)
    rw [show i-1+1=i by omega] at h
    omega
  obtain ⟨j,_,ji,ej⟩ := visit
  have hb : B<a j := by omega
  have md : m∣a j := by rw [ej];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨dn,ju⟩ := turn hm cut hb md
  have hj := (cut j hb).1
  have jlt : j+1< i-1 := by
    have n1 : j≠i-1 := by intro eq;rw [eq] at ej;omega
    have n2 : j+1≠i-1 := by intro eq;rw [eq] at ju;omega
    omega
  have close : T≤2^(n+7)*p := lb.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have lag : 2^(n+7)*a (i-1)+T≤2^(n+7)*a (j+1) := by
    have g := Nat.mul_le_mul_left (2^(n+7)) (show a (i-1)+p≤a (j+1) by omega)
    rw [mul_add] at g
    omega
  have fresh (u : ℕ) (_ : 1≤u) (uj : u≤j+1) : a u≠a (i-1) := by
    intro e
    have := a_injective e
    omega
  have good := (cut (i-1) (by nlinarith only [e,lb,big,Nat.le_mul_of_pos_right p wp])).2.1.mp up
  have np : ¬p∣m := fun h => pr.ne_one (Nat.eq_one_of_dvd_coprimes good h pd)
  rcases charge (a (i-1)) p (j+1) (a_pos (by omega)) (by omega) pr ub np pd
    (by omega) (by simpa only [Nat.add_sub_cancel,show j+1-2=j-1 by omega] using dn)
    (by simpa only [Nat.add_sub_cancel] using ju) lag fresh with
      ok|⟨k,s,t,_,su,_,_,_,_,_,_,ey⟩
  · exact ok
  exact (no_good hm su ey good).elim

set_option maxHeartbeats 1800000 in
private theorem from_prime {m B n T A p v i : ℕ} {E F : Finset ℕ}
    (hm : 1< m) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) (charge : ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t) (sieve : ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
        0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
        (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ F)
    (hi : 3≤ i) (up : a (i-1)<a i) (prior : a (i-1-1)<a (i-1))
    (mx : m+2≤A) (big : B+2*m+512*m^2<T)
    (pr : p.Prime) (vr : v.Prime) (lb : T≤p) (ub : p≤2*T) (vl : T≤v) (vu : v≤2*T)
    (eq : a i=p*v) (pd : p∣a (i-1)) (cap : a i≤2*T^2) (clean : a i∉F) :
    a (i-1)∈E ∨ ∃ k, 3≤k ∧ k≤ i ∧ a (k-1)<a (k-2) ∧ a (k-1)<a k ∧
      16*a i≤16*a k+T := by
  obtain ⟨w,e⟩ := pd
  have pp := pr.pos
  have wp := a_pos (show 1≤ i-1 by omega)
  have wh : 0<w := Nat.pos_of_mul_pos_left (by rwa [←e] : 0<p*w)
  have wv : w<v := lt_of_mul_lt_mul_left (by rwa [←e,←eq]) (Nat.zero_le _)
  by_cases far : w+m<v
  · exact .inl (far_apart hm cut charge hi prior (by omega) pr lb ub wh far eq e cap)
  by_cases pw : w.Prime
  · have pe : p≤A*T := ub.trans (Nat.mul_le_mul_right T (by omega))
    have ve : v≤A*T := vu.trans (Nat.mul_le_mul_right T (by omega))
    have h := sieve p v w 1 1 1 (v-w) pr vr pw pe ve (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (.inr (by omega))
    rw [one_mul,←eq] at h
    exact (clean h).elim
  have nz : w≠1 := by
    intro we
    rw [we,mul_one] at e
    have h := prime_spike hm cut (i:=i-1) (by omega) (by omega) (by omega) (by rwa [e]) prior
    rw [show i-1+1=i by omega,e,eq] at h
    nlinarith only [h,pp,show 2<v by omega]
  have sp : 16*(m*w.minFac)≤T := by
    have bound := (Nat.minFac_sq_le_self wh pw).trans (show w≤2*T by omega)
    by_contra! lt
    nlinarith only [Nat.pow_le_pow_left lt.le 2,
      Nat.mul_le_mul_left (256*m^2) bound,Nat.mul_lt_mul_of_pos_right
        (show 512*m^2<T by omega) (show 0<T by omega)]
  have loc : B+T<a i := by nlinarith only [eq,Nat.mul_le_mul lb vl,show B+2<T by omega]
  exact .inr (recent hm cut loc hi up (Nat.minFac_prime nz)
    (by rw [e]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _) sp)

set_option maxHeartbeats 1800000 in
private lemma in_product {t p q : ℕ} (t0 : t.Prime) (hp : p.Prime) (hq : q.Prime)
    (dvd : t∣p*q) : t=p ∨ t=q := by
  rcases t0.dvd_mul.mp dvd with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq t0 hp).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq t0 hq).mp h)

set_option maxHeartbeats 1800000 in
private theorem box_drop {m B n T A p q i : ℕ} {E P F : Finset ℕ}
    {G : ℕ → Finset ℕ}
    (hm : 1< m) (odd : m.Coprime 2) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))
    (spec : ∀ n d : ℕ, d ∈ G n ↔ d ≤ 2*T^2 ∧
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d)) (charge : ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t) (sieve : ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
        0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
        (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ F)
    (mx : m+2≤A) (big : B+2*m+512*m^2<T)
    (fe : F ⊆ P) (pred : ∀ i : ℕ, a (i+1) ∈ E ∨ a (i+1) ∈ G (n+n/2) → a i ∈ P)
    (succ : ∀ i : ℕ, a i ∈ E → a (i+1) ∈ P)
    (hp : p.Prime) (hq : q.Prime) (lp : T≤p) (lq : T≤q) (up : 4*p≤5*T) (uq : 4*q≤5*T)
    (i3 : 3≤ i) (eq : a i=p*q) (rise : a (i-1)<a i) (drop : a (i+1)<a i) :
    p*q∈P := by
  have tp : 0<T := by omega
  have cap : a i≤2*T^2 := by nlinarith only [eq,Nat.mul_le_mul up uq,sq_nonneg T]
  rw [←eq]
  by_cases bad : a i∈F
  · exact fe bad
  have arrival :
      a (i-1)∈E ∨ ∃ k, 3≤k ∧ k≤ i ∧ a (k-1)<a (k-2) ∧ a (k-1)<a k ∧
        16*a i≤16*a k+T := by
    rcases leave (show 2≤ i-1 by omega) with ⟨prior,e⟩|⟨prior,_⟩
    · rw [show i-1+1=i by omega,eq] at e
      obtain ⟨r,hr,dr,dp⟩ := common_prime e
      rcases in_product hr hp hq dr with eqp|eqq
      · subst r
        exact from_prime hm cut charge sieve i3 rise prior mx big hp hq lp (by omega)
          lq (by omega) eq dp cap bad
      · subst r
        exact from_prime hm cut charge sieve i3 rise prior mx big hq hp lq (by omega)
          lp (by omega) (eq.trans (mul_comm p q)) dp cap bad
    · right
      exact ⟨i,i3,le_rfl,by rwa [show i-2=i-1-1 by omega],rise,by omega⟩
  rcases arrival with early|⟨k,k3,ki,k1,k2,kt⟩
  · simpa only [show i-1+1=i by omega] using succ _ early
  apply pred
  have sh : 1<Nat.gcd (a (i+1)) (a i) := by
    rcases leave (show 2≤ i by omega) with hh|hh
    · exact hh.2
    · omega
  obtain ⟨r,pr,ry,rx⟩ := common_prime sh
  have rp := pr.pos
  have div := rx
  rw [eq] at div
  obtain ⟨rb,rb',scale⟩ : T≤r ∧ r≤2*T ∧ 4*a i≤5*T*r := by
    rcases in_product pr hp hq div with e|e
    · subst r
      exact ⟨lp,by omega,by nlinarith only [eq,Nat.mul_le_mul_right p uq]⟩
    · subst r
      exact ⟨lq,by omega,by nlinarith only [eq,Nat.mul_le_mul_right q up]⟩
  have nr : ¬r∣m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have gap := Nat.le_of_dvd (show 0<a i-a (i+1) by omega) (Nat.dvd_sub rx ry)
  have delay := delay_arith (n:=n) (r:=T) (Nat.le_mul_of_pos_left _ (by positivity))
    kt (show a (i+1)+T≤a i by omega)
  rcases charge (a (i+1)) r k (a_pos (by omega)) (by omega) pr rb' nr ry k3 k1 k2
    delay (fresh_after ki) with
    ok|⟨c,s,t,cp,sup,ps,pt,ns,nt,st,lower,y⟩
  · exact .inl ok
  obtain ⟨w,pw,w3,wd⟩ := common_factor hm odd
  have c3 := w3.trans (Nat.le_of_dvd cp ((sup w pw).mpr wd))
  have rle : r≤t := by
    have opt := (shared_both sup ps pt st y pr ry nr le_rfl).2
    omega
  have sy : 3*s*r≤a (i+1) := by
    rw [y]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right s c3) rle
  have upper : 12*s<5*T := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
    nlinarith only [scale,sy,drop]
  exact Or.inr ((spec _ _).mpr ⟨by omega,c,s,t,k,cp,sup,ps,pt,ns,nt,st,lower,y,
    k3,k1,k2,by omega,fresh_after ki⟩)

set_option maxHeartbeats 1800000 in
private theorem ordered_products {p q r s : ℕ} (hp : p.Prime) (_hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime)
    (e : p*q=r*s) (ord : p≤q ↔ r≤ s) : p=r ∧ q=s := by
  have pd : p∣r*s := by rw [←e];exact dvd_mul_right _ _
  rcases in_product hp hr hs pd with h|h
  · subst r
    exact ⟨rfl,Nat.mul_left_cancel hp.pos e⟩
  · subst s
    rw [mul_comm r p] at e
    have h := Nat.mul_left_cancel hp.pos e
    omega

set_option maxHeartbeats 1800000 in
private theorem box_count {m B n T A : ℕ}
    {E S F : Finset ℕ} {G : ℕ → Finset ℕ}
    (hm : 1< m) (odd : m.Coprime 2) (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))
    (miss : ∀ j, 1≤j → a j≠m)
    (spec : ∀ n d : ℕ, d ∈ G n ↔ d ≤ 2*T^2 ∧
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d)) (charge : ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t) (sieve : ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
        0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
        (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ F)
    (mx : m+2≤A) (big : B+2*m+512*m^2<T)
    (box : ∀ p ∈ S, Nat.Prime p ∧ 2*m ∣ p+1 ∧ T ≤ p ∧ 4*p ≤ 5*T) :
    S.card^2 ≤ 2*((G (n+n/2)).card+3*E.card+F.card) := by
  obtain ⟨P,sz,_,inc,pred,succ⟩ := account E F (G (n+n/2))
  have place (p q : ℕ) (ps : p∈S) (qs : q∈S) (qp : q≤p) : q*p∈P := by
    obtain ⟨hp,hc,lp,up⟩ := box p ps
    obtain ⟨hq,_,lq,uq⟩ := box q qs
    obtain ⟨i,hi,eq,rise,fall⟩ := rows hm cut miss p hp (by omega) hc q hq (by omega) qp
    exact box_drop hm odd cut spec charge sieve mx big inc pred succ hq hp lq lp uq up hi eq rise fall
  let f : ℕ × ℕ → ℕ × Bool := fun x => (x.1*x.2,decide (x.1≤x.2))
  have send : Set.MapsTo f (↑(S ×ˢ S) : Set (ℕ × ℕ)) ↑(P ×ˢ (univ : Finset Bool)) := by
    rintro ⟨p,q⟩ h
    obtain ⟨ps,qs⟩ := mem_product.mp h
    apply mem_product.mpr
    refine ⟨?_,mem_univ _⟩
    change p*q∈P
    rcases le_total p q with h|h
    · exact place q p qs ps h
    · rw [mul_comm]
      exact place p q ps qs h
  have inj : Set.InjOn f (↑(S ×ˢ S) : Set (ℕ × ℕ)) := by
    rintro ⟨p,q⟩ h ⟨r,s⟩ k e
    obtain ⟨ps,qs⟩ := mem_product.mp h
    obtain ⟨rs,ss⟩ := mem_product.mp k
    change (p*q,decide (p≤q))=(r*s,decide (r≤ s)) at e
    have o : p≤q ↔ r≤ s := by
      have t : decide (p≤q)=decide (r≤ s) := (Prod.mk.inj e).2
      constructor
      · intro h
        apply of_decide_eq_true
        rw [← t];exact decide_eq_true h
      · intro h
        apply of_decide_eq_true
        rw [t];exact decide_eq_true h
    obtain ⟨h1,h2⟩ := ordered_products (box p ps).1 (box q qs).1 (box r rs).1 (box s ss).1
      (Prod.mk.inj e).1 o
    rw [h1,h2]
  have bound := card_le_card_of_injOn f send inj
  rw [card_product,card_product,show (univ : Finset Bool).card=2 by decide] at bound
  rw [sq]
  omega

set_option maxHeartbeats 1800000 in
private theorem growth_arith {k n : ℕ} (ks : 6≤k) (ns : 4≤n) :
    (k+1)*(n+n/2)+6≤2*(k*n) := by
  have e : 2*(n+n/2)≤3*n := by omega
  nlinarith only [Nat.mul_le_mul_left (k+1) e,Nat.mul_le_mul_right n ks,ns]

set_option maxHeartbeats 1800000 in
/-- Integer form of the amplification argument. Starting from any linear
bound in n, improve its integer coefficient one step at a time. The size
threshold may change at each step. No uniformity in n is required. -/
private theorem amplify (X : ℕ → ℕ → ℕ) (L C : ℕ)
    (large : 4≤L)
    (all : ∀ n : ℕ, L≤n → ∃ Y : ℕ, ∀ T : ℕ, Y<T → X T n ≤ C*n*T^2)
    (step : ∀ n : ℕ, L≤n → ∃ Y : ℕ, ∀ T : ℕ, Y<T →
      2*X T n ≤ X T (n+n/2)+6*T^2) :
    ∀ n : ℕ, L≤n → ∃ Y : ℕ, ∀ T : ℕ, Y<T → X T n ≤ 6*n*T^2 := by
  induction C with
  | zero =>
    intro n h
    obtain ⟨Y,b⟩ := all n h
    exact ⟨Y,fun T t => (b T t).trans (by simp)⟩
  | succ k ih =>
    by_cases ks : 6≤k
    · apply ih
      intro n h
      obtain ⟨Y,b⟩ := all (n+n/2) (by omega)
      obtain ⟨Z,d⟩ := step n h
      refine ⟨Y+Z,?_⟩
      intro T t
      have bound := Nat.mul_le_mul_right (T^2) (growth_arith ks (large.trans h))
      nlinarith only [d T (by omega),b T (by omega),bound]
    · intro n h
      obtain ⟨Y,b⟩ := all n h
      exact ⟨Y,fun T t => (b T t).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))⟩

set_option maxHeartbeats 1800000 in
private lemma count_upper {m n T C : ℕ} {G : ℕ → Finset ℕ} {S : Finset ℕ}
    (spec : ∀ n d : ℕ, d ∈ G n ↔ d ≤ 2*T^2 ∧
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d))
    (bound : (Nat.log 2 T+1)^2*S.card≤C*n*T^2)
    (all : ∀ k r t : ℕ, 0 < k → (∀ p : ℕ, p.Prime → p ∣ k → p ∣ m) →
        r.Prime → t.Prime → r ≤ t → T ≤ 2^n * r → k*r*t ≤ 4*T^2 → k*r*t ∈ S) :
    (Nat.log 2 T+1)^2*(G n).card≤C*n*T^2 := by
  have sub : G n⊆S := by
    intro d h
    obtain ⟨size,k,r,t,_,kp,supp,pr,pt,_,_,lo,rs,eq,_⟩ := (spec n d).mp h
    rw [eq]
    exact all k r t kp (fun p pp => (supp p pp).mp) pr pt lo rs (by omega)
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans bound

set_option maxHeartbeats 1800000 in
private lemma weighted_step {S n Z Q x y e f : ℕ} (sn : S≤n)
    (e0 : n^2*Z*e≤Q) (f0 : n^2*Z*f≤Q) (size : 2*x≤y+3*e+3*f) :
    2*(S^2*Z*x)≤S^2*Z*y+6*Q := by
  have le := Nat.mul_le_mul_right Z (Nat.pow_le_pow_left sn 2)
  nlinarith only [Nat.mul_le_mul_left (S^2*Z) size,e0,f0,
    Nat.mul_le_mul_right e le,Nat.mul_le_mul_right f le]

set_option maxHeartbeats 1800000 in
private lemma last_bound {S C Z Q x b e f : ℕ} (lo : 40*C^2<S) (sp : 0<S) (qp : 0<Q)
    (g : S^2*Z*x≤6*(S+S/2)*Q)
    (e0 : S^2*Z*e≤Q) (f0 : S^2*Z*f≤Q) (many : Q≤C^2*(Z*b))
    (bound : b≤2*(x+3*e+f)) : False := by
  have h : S^2*Z*b≤40*S*Q := by
    nlinarith only [g,e0,f0,Nat.mul_le_mul_left (S^2*Z) bound,
      Nat.mul_le_mul_right Q (show S+S/2≤2*S by omega),
      Nat.le_mul_of_pos_left Q sp]
  have gap : 40*C^2*S*Q<S^2*Q := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lo sp) qp]
  nlinarith only [gap,Nat.mul_le_mul_left (C^2) h,Nat.mul_le_mul_left (S^2) many]

set_option maxHeartbeats 1800000 in
private theorem groups (m T : ℕ) : ∃ G : ℕ → Finset ℕ, ∀ n d : ℕ, d ∈ G n ↔ d ≤ 2*T^2 ∧
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d) := by
  classical
  let P := fun n d : ℕ =>
      ∃ k r t u : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
        r.Prime ∧ t.Prime ∧ ¬ r ∣ m ∧ ¬ t ∣ m ∧
        r ≤ t ∧ T ≤ 2^n*r ∧ d=k*r*t ∧
        3 ≤ u ∧ a (u-1) < a (u-2) ∧ a (u-1) < a u ∧
        4*d+9*r ≤ 4*a u ∧ (∀ j : ℕ, 1 ≤ j → j ≤ u → a j ≠ d)
  refine ⟨fun n => (Finset.range (2*T^2+1)).filter (P n),?_⟩
  intro n d
  rw [mem_filter,mem_range,Nat.lt_succ_iff]

/-- Narrow boxes of primes in a fixed reduced residue class, infinitely often. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ∃ C : ℕ, ∀ B : ℕ, ∃ T : ℕ, ∃ S : Finset ℕ,
    B < T ∧ T ≤ C * (Nat.log 2 T + 1) * S.card ∧
    ∀ p ∈ S, Nat.Prime p ∧ 2*m ∣ p+1 ∧ T ≤ p ∧ 4*p ≤ 5*T

/-- A linear-in-n upper bound for numbers with two large prime factors
and a cofactor supported on a prescribed finite set of primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ T : ℕ, B < T →
    ∃ S : Finset ℕ, (Nat.log 2 T + 1)^2 * S.card ≤ C * n * T^2 ∧
      ∀ k r t : ℕ, 0 < k → (∀ p : ℕ, p.Prime → p ∣ k → p ∣ m) →
        r.Prime → t.Prime → r ≤ t → T ≤ 2^n * r → k*r*t ≤ 4*T^2 → k*r*t ∈ S

/-- A two-prime sieve with a fixed nonzero shift. The extra independent
prime r and bounded multiplier k put this on the same scale as H2. -/
def H3 : Prop :=
  ∀ A C : ℕ, ∃ B : ℕ, ∀ T : ℕ, B < T →
    ∃ E : Finset ℕ, C * (Nat.log 2 T + 1)^2 * E.card ≤ T^2 ∧
      ∀ r p q k u v j : ℕ, r.Prime → p.Prime → q.Prime → r ≤ A*T → p ≤ A*T →
        0<k → k≤A → 0<u → u≤A → 0<v → v≤A → 0<j → j≤A →
        (u*p+j=v*q ∨ v*q+j=u*p) → k*r*p ∈ E

/-- Delays measured by a fall followed by a rise to height a i.
At level n a delay has length at least T / 2^(n+7). Among such delayed
numbers with an external prime divisor at most 2T, all but a sparse set
are full products with two external primes at least T / 2^(n+n/2).
Only a tail classification is assumed. -/
def H4 : Prop :=
  ∀ m B : ℕ, 1 < m → m.Coprime 2 →
    (∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1)))) →
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∃ Y : ℕ, ∀ T : ℕ, Y < T →
      ∃ E : Finset ℕ, n^2 * (Nat.log 2 T + 1)^2 * E.card ≤ T^2 ∧
        ∀ y r i : ℕ, 0 < y → y ≤ 4*T^2 → r.Prime → r ≤ 2*T → ¬ r ∣ m → r ∣ y →
          3 ≤ i → a (i-1) < a (i-2) → a (i-1) < a i →
          2^(n+7)*y + T ≤ 2^(n+7)*a i →
          (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ y) →
          y ∈ E ∨ ∃ k s t : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ m)) ∧
            s.Prime ∧ t.Prime ∧ ¬ s ∣ m ∧ ¬ t ∣ m ∧
            s ≤ t ∧ T ≤ 2^(n+n/2)*s ∧ y=k*s*t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a387231_c2.main := by
  intro boxes productCount smallSieve delays
  refine ⟨fun _ hn => a_pos hn, a_injective.injOn, ?_⟩
  intro m hm
  change 1≤ m at hm
  change ∃ i : ℕ, 1≤ i ∧ a i=m
  by_contra! miss
  have h : 1< m := by have := miss 1 le_rfl;rw [a_one] at this;omega
  obtain ⟨B,cut⟩ := cutoff hm miss
  have odd : m.Coprime 2 := by
    apply Nat.coprime_comm.mp
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro even
    obtain ⟨i,hi,e⟩ := cover_even h cut m h even
    exact miss i hi e
  obtain ⟨C,row⟩ := boxes m h
  obtain ⟨K,upper⟩ := productCount m h
  obtain ⟨N,delay⟩ := delays m B h odd cut
  let L := 40*C^2+32*m+N+4
  have hl : 4≤L := by unfold L;omega
  have ln : N<L := by unfold L;omega
  have mx : 40*C^2<L := by unfold L;omega
  choose G spec using groups m
  let X := fun T n : ℕ => L^2*(Nat.log 2 T+1)^2*(G T n).card
  have all (n : ℕ) (nl : L≤n) : ∃ Y : ℕ, ∀ T : ℕ, Y<T → X T n≤L^2*K*n*T^2 := by
    obtain ⟨Y,b⟩ := upper n (by omega)
    refine ⟨Y,?_⟩
    intro T ty
    obtain ⟨S,size,s⟩ := b T ty
    have z := count_upper (spec T) size s
    unfold X
    nlinarith only [Nat.mul_le_mul_left (L^2) z]
  have recStep (n : ℕ) (nl : L≤n) :
      ∃ Y : ℕ, ∀ T : ℕ, Y<T → 2*X T n≤X T (n+n/2)+6*T^2 := by
    let A := (4*2^n+2)*2^(n+n/2)+2
    obtain ⟨Y,b⟩ := delay n (by omega)
    obtain ⟨Z,s⟩ := smallSieve A (n^2)
    refine ⟨Y+Z+2^n*B+2,?_⟩
    intro T ty
    obtain ⟨E,el,ee⟩ := b T (by omega)
    obtain ⟨F,fl,ff⟩ := s T (by omega)
    have sm : 16*m*2^n≤2^(n+n/2) := by
      rw [pow_add,mul_comm (16*m)]
      apply Nat.mul_le_mul_left
      have := Nat.lt_two_pow_self (n:=n/2)
      unfold L at nl
      omega
    exact weighted_step nl el fl (double_test h odd cut (spec T) ee ff sm le_rfl
      (by omega) (by omega))
  obtain ⟨Y,cnt⟩ := amplify X L (L^2*K) hl all recStep (L+L/2) (by omega)
  obtain ⟨J,b⟩ := delay L ln
  obtain ⟨Z,s⟩ := smallSieve (m+2) (L^2)
  obtain ⟨T,S,gt,many,ps⟩ := row (B+2*m+512*m^2+Y+J+Z)
  obtain ⟨E,el,ee⟩ := b T (by omega)
  obtain ⟨F,fl,ff⟩ := s T (by omega)
  have sz := box_count h odd cut miss (spec T) ee ff le_rfl (by omega) ps
  have low : T^2 ≤ C^2*((Nat.log 2 T+1)^2*S.card^2) := by
    simpa only [mul_pow,mul_assoc] using Nat.pow_le_pow_left many 2
  have tp : 0<T := by omega
  exact last_bound mx (by omega) (by positivity) (cnt T (by omega)) el fl low sz

end OMA.R_oeis_a387231_c2_R3
