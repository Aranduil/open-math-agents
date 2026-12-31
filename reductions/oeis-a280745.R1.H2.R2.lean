import OMAReductions.R_oeis_a280745_R1

-- Reduction oeis-a280745.R1.H2.R2 of step oeis-a280745.R1.H2
-- Credit: @GTXFerrari

/-!
# A test involving only triples of primes

Sources: https://oeis.org/A280745, https://oeis.org/A280864 and
https://oeis.org/A280864/a280864_5.txt, especially (1.5) and (3.1.5).
See notes 2614742 and 2721934. The general lemmas on valid extensions,
first pairs and simultaneous returns below come from HoganV, PR 301691
(Apache-2.0, referenced below). The argument after them replaces the
growth estimates in that PR by order statements about the values 3*q.

Suppose p is still unseen and p < 2*q. When a new run starts at c*q,
a comparison with gcd(c,previous)*p forces c to divide the previous term.
Thus if q and 2*q have already occurred, either 3 divides c or 3*q
is a candidate for the next term (or has already occurred). A multiple
of 3*q has to occur by the end of that run. Apply this to the largest
prime q below p at the first bad introduction of p.
-/

namespace OMA.R_oeis_a280745_R1_H2_R2

open OMA.S_oeis_a280745

/-- Of all multiples of 3*q, the first to occur is 3*q itself. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ q i : ℕ, q.Prime → 1 ≤ i →
    3*q ∣ a i → ∃ k, 1 ≤ k ∧ k ≤ i ∧ a k = 3*q

/-- Before 3*q occurs, a larger prime than q has already occurred as a term. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ q k : ℕ, q.Prime → 1 ≤ k →
    a k = 3*q → ∃ j, 1 ≤ j ∧ j < k ∧ (a j).Prime ∧ q < a j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5762e32979fd9657fb7750c226ec6d1707bec998/reductions/oeis-a280745.R1.H2.R1.lean#L43-L371
-- HoganV, PR 301691, with one unused binder renamed. See also the related zero-based result by cybergenesis621
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01235859a26fc1595d9148f92e6753082c6485bc/reductions/OeisA280864.conjecture.R1.lean#L132-L324 (via LTS Wiki)
/-- Append all the unmatched primes, together with a fresh prime larger
than the whole prefix. No hypothesis on the unused tail is necessary. -/
lemma append_choice (k : ℕ) (b : ℕ → ℕ) :
    ∃ x : ℕ, 0 < x ∧ (∀ i, 1 ≤ i → i ≤ k → b i ≠ x) ∧
      (0 < b k → ∀ p : ℕ, p.Prime → p ∣ b k →
        (p ∣ x ↔ ¬ (1 < k ∧ p ∣ b (k-1)))) := by
  let S := (b k).primeFactors.filter fun p => ¬ (1 < k ∧ p ∣ b (k-1))
  let d := ∏ p ∈ S, p
  have primes (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hd : 0 < d := Finset.prod_pos fun p h => (primes p h).pos
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes ((Finset.range (k+1)).sup b + 1)
  have small (i) (hi : i ≤ k) : b i < r :=
    lt_of_le_of_lt (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega))) hr
  refine ⟨d*r, Nat.mul_pos hd hrp.pos, ?_, ?_⟩
  · intro i _ hi
    exact ne_of_lt ((small i hi).trans_le (Nat.le_of_dvd (Nat.mul_pos hd hrp.pos)
      (Nat.dvd_mul_left r d)))
  · intro hb p hp hpb
    have hpr : ¬ p ∣ r := by
      rw [Nat.prime_dvd_prime_iff_eq hp hrp]
      exact ((Nat.le_of_dvd hb hpb).trans_lt (small k le_rfl)).ne
    have hs : p ∣ d ↔ p ∈ S := by
      rw [← Nat.primeFactors_prod primes, Nat.mem_primeFactors_of_ne_zero hd.ne',
        and_iff_right hp]
    rw [hp.dvd_mul, or_iff_left hpr, hs, Finset.mem_filter,
        and_iff_right (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb.ne'⟩)]

/-- Every finite prefix satisfying the completed run conditions extends.
The diagonal of the successive updates retains each coordinate forever. -/
lemma prolong {a : ℕ → ℕ} {n : ℕ} (_hn : 1 ≤ n)
    (pos : ∀ i, 1 ≤ i → i ≤ n → 0 < a i)
    (new : ∀ i j, 1 ≤ i → i < j → j ≤ n → a i ≠ a j)
    (runs : ∀ k, 1 ≤ k → k < n → ∀ p : ℕ, p.Prime → p ∣ a k →
      (p ∣ a (k+1) ↔ ¬ (1 < k ∧ p ∣ a (k-1)))) :
    ∃ f, Valid f ∧ ∀ i ≤ n, f i = a i := by
  choose nextX nextPos nextNew nextRun using append_choice
  let u : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) a
    (fun k b => if k < n then b else Function.update b (k+1) (nextX k b))
  let f := fun i => u i i
  have stable (k i : ℕ) (hi : i ≤ k) : f i = u k i := by
    induction k, hi using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      change f i = (if k < n then u k else Function.update (u k) (k+1) (nextX k (u k))) i
      split
      · exact ih
      · rw [Function.update_of_ne (by omega : i ≠ k+1)]
        exact ih
  have initial (i : ℕ) (hi : i ≤ n) : u i = a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (if i < n then u i else Function.update (u i) (i+1) (nextX i (u i))) = a
      rw [if_pos (by omega : i < n)]
      exact ih (by omega)
  have keep (i : ℕ) (hi : i ≤ n) : f i = a i := by simp only [f, initial i hi]
  have added (k : ℕ) (hk : n ≤ k) : f (k+1) = nextX k (u k) := by
    change (if k < n then u k else Function.update (u k) (k+1) (nextX k (u k))) (k+1) = _
    rw [if_neg (not_lt.mpr hk), Function.update_self]
  have good (i : ℕ) (hi : 1 ≤ i) : 0 < f i := by
    rcases le_or_gt i n with h|h
    · rw [keep i h]; exact pos i hi h
    · obtain _|k := i
      · omega
      · rw [added k (by omega)]; exact nextPos k (u k)
  have diff (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : f i ≠ f j := by
    rcases le_or_gt j n with h|h
    · rw [keep i (by omega), keep j h]; exact new i j hi hij h
    · obtain _|k := j
      · omega
      · rw [stable k i (by omega), added k (by omega)]
        exact nextNew k (u k) i hi (by omega)
  refine ⟨f, ⟨good, ?_, ?_⟩, keep⟩
  · intro i j hi hj eq
    exact le_antisymm (le_of_not_gt fun h => diff j i hj h eq.symm)
      (le_of_not_gt fun h => diff i j hi h eq)
  · intro k hk p hp hpk
    have rule : p ∣ f (k+1) ↔ ¬ (1 < k ∧ p ∣ f (k-1)) := by
      rcases lt_or_ge k n with h|h
      · rw [keep (k+1) (by omega), keep (k-1) (by omega)]
        rw [keep k h.le] at hpk
        exact runs k hk h p hp hpk
      · have hpos := good k hk
        rw [stable k k le_rfl] at hpk hpos
        rw [added k h, stable k (k-1) (by omega)]
        exact nextRun k (u k) hpos p hp hpk
    split
    · subst k; exact rule.mpr (by omega)
    · have h : 1 < k := by omega
      rw [and_iff_right h] at rule
      change Xor (p ∣ f (k-1)) (p ∣ f (k+1))
      rcases Classical.em (p ∣ f (k-1)) with hprev|hprev
      · exact Or.inl ⟨hprev, fun he => rule.mp he hprev⟩
      · exact Or.inr ⟨rule.mpr hprev, hprev⟩

/-- The infima in the problem are attained, including at index 1. -/
lemma realizes {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    ∃ f, Valid f ∧ ∀ i, 1 ≤ i → i ≤ n → f i = a i := by
  induction n with
  | zero =>
    obtain ⟨f, hf, _⟩ := prolong (a := fun _ => 1) (n := 1) le_rfl
      (fun _ _ _ => Nat.one_pos) (by intros; omega) (by intros; omega)
    exact ⟨f, hf, by intros; omega⟩
  | succ n ih =>
    obtain ⟨b, hb, eq⟩ := ih
    let S := {v : ℕ | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < n+1 → f i = a i) ∧ f (n+1) = v}
    have h : S.Nonempty := ⟨b (n+1), b, hb, fun i hi h => eq i hi (by omega), rfl⟩
    have mem : a (n+1) ∈ S := by
      rw [ha (n+1) (by omega)]
      exact Nat.sInf_mem h
    obtain ⟨f, hf, pre, last⟩ := mem
    refine ⟨f, hf, fun i hi h => ?_⟩
    rcases h.eq_or_lt with rfl|h
    · exact last
    · exact pre i hi h

lemma lex_valid {a : ℕ → ℕ} (ha : IsLexEarliest a) : Valid a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨f, hf, eq⟩ := realizes ha i
    rw [← eq i hi le_rfl]; exact hf.1 i hi
  · intro i j hi hj he
    obtain ⟨f, hf, eq⟩ := realizes ha (i+j)
    apply hf.2.1 i j hi hj
    rw [eq i hi (by omega), eq j hj (by omega), he]
  · intro k hk p hp hpk
    obtain ⟨f, hf, eq⟩ := realizes ha (k+1)
    rw [← eq k hk (by omega)] at hpk
    have h := hf.2.2 k hk p hp hpk
    by_cases he : k = 1
    · subst k; simpa only [if_true, eq 2 (by omega) le_rfl] using h
    · rw [if_neg he, eq (k-1) (by omega) (by omega), eq (k+1) (by omega) le_rfl] at h
      rw [if_neg he]; exact h

lemma run {a : ℕ → ℕ} (ha : Valid a) {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hd : p ∣ a k) : p ∣ a (k+1) ↔ ¬ (1 < k ∧ p ∣ a (k-1)) := by
  have h := ha.2.2 k hk p hp hd
  split at h
  · subst k; exact iff_of_true h (by omega)
  · rw [and_iff_right (by omega : 1 < k)]
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact iff_of_false h₂ (not_not.mpr h₁)
    · exact iff_of_true h₁ h₂

/-- Only the prime divisors of the previous term need to be preserved
when replacing a choice. This form also covers the very first choice. -/
lemma greedy {a : ℕ → ℕ} (ha : IsLexEarliest a) {n x : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (fresh : ∀ i, 1 ≤ i → i < n → a i ≠ x)
    (same : 1 < n → ∀ q : ℕ, q.Prime → q ∣ a (n-1) → (q ∣ x ↔ q ∣ a n)) :
    a n ≤ x := by
  have hv := lex_valid ha
  let b := fun i => if i < n then a i else x
  have old (i : ℕ) (h : i < n) : b i = a i := if_pos h
  have last : b n = x := if_neg (lt_irrefl n)
  have pb (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ n) : 0 < b i := by
    unfold b; split
    · exact hv.1 i hi
    · exact hx
  have nb (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) : b i ≠ b j := by
    rw [old i (by omega)]
    rcases hj.eq_or_lt with rfl|h
    · rw [last]; exact fresh i hi hij
    · rw [old j h]; exact fun he => hij.ne (hv.2.1 i j hi (by omega) he)
  have rb (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) (p : ℕ) (hp : p.Prime) (hd : p ∣ b k) :
      p ∣ b (k+1) ↔ ¬ (1 < k ∧ p ∣ b (k-1)) := by
    rw [old k hkn] at hd
    rw [old (k-1) (by omega), ← run hv hk hp hd]
    by_cases h : k+1 = n
    · subst n
      rw [last]
      exact same (by omega) p hp hd
    · rw [old (k+1) (by omega)]
  obtain ⟨f, hf, he⟩ := prolong hn pb nb rb
  rw [ha n hn]
  exact Nat.sInf_le ⟨f, hf, fun i _ h => (he i h.le).trans (old i h), (he n le_rfl).trans last⟩

lemma first_one {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 1 = 1 :=
  le_antisymm (greedy ha le_rfl Nat.one_pos (by intros; omega) (by intros; omega))
    ((lex_valid ha).1 1 le_rfl)

lemma first_index {a : ℕ → ℕ} (ha : IsLexEarliest a) {p t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hd : p ∣ a t) :
    ∃ j, 2 ≤ j ∧ j ≤ t ∧ p ∣ a j ∧ ∀ i, 1 ≤ i → i < j → ¬p ∣ a i := by
  have h : ∃ i : ℕ, 1 ≤ i ∧ p ∣ a i := ⟨t, ht, hd⟩
  have hmin := Nat.find_spec h
  have hn : Nat.find h ≠ 1 := by
    intro he
    rw [he, first_one ha] at hmin
    exact hp.not_dvd_one hmin.2
  exact ⟨Nat.find h, by omega, Nat.find_min' h ⟨ht,hd⟩, hmin.2,
    fun _ hi hlt hdvd => Nat.find_min h hlt ⟨hi, hdvd⟩⟩

/-- At the debut of p we may strip the cofactor down to its gcd
with the previous term, without losing freshness or changing any
required divisibility. Consequently the whole cofactor divides it. -/
lemma cofactor {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p d : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (he : a n = d*p) (hf : ∀ i, 1 ≤ i → i < n → ¬p ∣ a i) :
    d ∣ a (n-1) := by
  have hpos := (lex_valid ha).1 n (by omega)
  rw [he] at hpos
  have hd := Nat.pos_of_dvd_of_pos (dvd_mul_right d p) hpos
  let g := Nat.gcd d (a (n-1))
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have hg := Nat.pos_of_dvd_of_pos gd hd
  have le : a n ≤ g*p := by
    apply greedy ha (by omega) (Nat.mul_pos hg hp.pos)
    · intro i hi hin eq
      exact hf i hi hin (eq.symm ▸ Nat.dvd_mul_left p g)
    · intro _ q hq hprev
      have hqp : ¬ q ∣ p := by
        rw [Nat.prime_dvd_prime_iff_eq hq hp]
        rintro rfl
        exact hf (n-1) (by omega) (by omega) hprev
      rw [he, hq.dvd_mul, hq.dvd_mul, or_iff_left hqp, or_iff_left hqp]
      exact ⟨fun h => dvd_trans h gd, fun h => Nat.dvd_gcd h hprev⟩
  rw [he] at le
  have eq := le_antisymm (Nat.le_of_mul_le_mul_right le hp.pos) (Nat.le_of_dvd hd gd)
  exact eq.symm ▸ (show g ∣ a (n-1) from Nat.gcd_dvd_right _ _)

/-- Simultaneous obstruction: at a debut d*p every smaller prime q
already occurs in a multiple of d*q, even if q itself is forbidden. -/
lemma shadow {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p d q : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (he : a n = d*p) (hf : ∀ i, 1 ≤ i → i < n → ¬p ∣ a i)
    (hq : q.Prime) (hqp : q < p) :
    ∃ i, 1 ≤ i ∧ i < n ∧ d*q ∣ a i := by
  have hpos := (lex_valid ha).1 n (by omega)
  rw [he] at hpos
  have hd := Nat.pos_of_dvd_of_pos (dvd_mul_right d p) hpos
  by_contra no
  have absorb (h : q ∣ a (n-1)) : q ∣ d := by
    by_contra nd
    have cop := (hq.coprime_iff_not_dvd.mpr nd).symm
    exact no ⟨n-1, by omega, by omega, cop.mul_dvd_of_dvd_of_dvd (cofactor ha hn hp he hf) h⟩
  have le : a n ≤ d*q := by
    apply greedy ha (by omega) (Nat.mul_pos hd hq.pos)
    · intro i hi hin eq
      exact no ⟨i, hi, hin, dvd_of_eq eq.symm⟩
    · intro _ r hr hprev
      rw [he, hr.dvd_mul, hr.dvd_mul]
      constructor
      · rintro (h|h)
        · exact Or.inl h
        · have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
          subst r; exact Or.inl (absorb hprev)
      · rintro (h|h)
        · exact Or.inl h
        · have e := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
          subst r; exact (hf (n-1) (by omega) (by omega) hprev).elim
  rw [he] at le
  exact (Nat.mul_lt_mul_of_pos_left hqp hd).not_ge le

/-- Discovery order follows from the simultaneous divisibility statement,
without any growth hypothesis. -/
lemma before {a : ℕ → ℕ} (ha : IsLexEarliest a) {p n q t : ℕ} (hp : p.Prime)
    (hf : ∀ i, 1 ≤ i → i < n → ¬p ∣ a i) (hq : q.Prime)
    (ht : 1 ≤ t) (htn : t < n) (hd : q ∣ a t) : q < p := by
  rcases lt_trichotomy q p with h|rfl|h
  · exact h
  · exact (hf t ht htn hd).elim
  · obtain ⟨j, hj, hjt, hqj, hfirst⟩ := first_index ha hq ht hd
    obtain ⟨d, he⟩ := hqj
    obtain ⟨i, hi, hij, hdi⟩ := shadow ha hj hq (he.trans (Nat.mul_comm _ _)) hfirst hp h
    exact (hf i hi (by omega) (dvd_trans (Nat.dvd_mul_left p d) hdi)).elim

/-- The first two occurrences of a prime are adjacent. If the first
is not the prime itself, the second one is; otherwise it is its double. -/
lemma birth {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hd : p ∣ a n) (hf : ∀ i, 1 ≤ i → i < n → ¬p ∣ a i) :
    (a n = p ∧ a (n+1) = 2*p) ∨ (a n ≠ p ∧ a (n+1) = p) := by
  have hv := lex_valid ha
  have hn' : 2 ≤ n := by
    by_contra! h
    rw [show n = 1 by omega, first_one ha] at hd
    exact hp.not_dvd_one hd
  have hr (q : ℕ) (hq : q.Prime) (hqv : q ∣ a n) :
      q ∣ a (n+1) ↔ ¬q ∣ a (n-1) := by
    rw [run hv hn hq hqv, and_iff_right (by omega : 1 < n)]
  have nextp := (hr p hp hd).mpr (hf (n-1) (by omega) (by omega))
  have pos := hv.1 (n+1) (by omega)
  have fresh (x : ℕ) (hx : p ∣ x) (hne : a n ≠ x) :
      ∀ i, 1 ≤ i → i < n+1 → a i ≠ x := by
    intro i hi hil eq
    rcases lt_or_eq_of_le (show i ≤ n by omega) with h|rfl
    · exact hf i hi h (eq.symm ▸ hx)
    · exact hne eq
  by_cases naked : a n = p
  · left
    have pp := hp.pos
    have le : a (n+1) ≤ 2*p := by
      apply greedy ha (by omega) (by omega) (fresh _ (Nat.dvd_mul_left p 2) (by omega))
      intro _ q hq hqv
      rw [Nat.add_sub_cancel, naked] at hqv
      have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqv
      subst q; exact iff_of_true (Nat.dvd_mul_left p 2) nextp
    have ne : a (n+1) ≠ p := fun e => by
      have := hv.2.1 n (n+1) hn (by omega) (naked.trans e.symm)
      omega
    obtain ⟨m, hm⟩ := nextp
    have hm2 : 2 ≤ m := by
      by_contra! h
      rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> simp only [mul_zero, mul_one] at hm <;> omega
    refine ⟨naked, le_antisymm le ?_⟩
    rw [hm, mul_comm p]
    exact Nat.mul_le_mul_right p hm2
  · right
    refine ⟨naked, le_antisymm ?_ (Nat.le_of_dvd pos nextp)⟩
    obtain ⟨d, he⟩ := hd
    have hdprev := cofactor ha hn' hp (he.trans (Nat.mul_comm _ _)) hf
    apply greedy ha (by omega) hp.pos (fresh p (dvd_refl _) naked)
    intro _ q hq hqv
    rw [Nat.add_sub_cancel] at hqv
    constructor
    · intro h; exact dvd_trans h nextp
    · intro h
      have hnot := (hr q hq hqv).mp h
      rw [he, hq.dvd_mul] at hqv
      exact hqv.resolve_right fun hdq => hnot (dvd_trans hdq hdprev)

lemma multiple_ge_three {q x : ℕ} (hd : q ∣ x) (hx : 0 < x) (hne : x ≠ q)
    (hne' : x ≠ 2*q) : 3*q ≤ x := by
  obtain ⟨d, hd⟩ := hd
  rw [mul_comm] at hd
  have h3 : 3 ≤ d := by
    by_contra! h
    interval_cases d
    · rw [zero_mul] at hd; omega
    · rw [one_mul] at hd; exact hne hd
    · exact hne' hd
  rw [hd]; exact Nat.mul_le_mul_right q h3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5762e32979fd9657fb7750c226ec6d1707bec998/reductions/oeis-a280745.R1.H2.R1.lean#L400-L431
/-- At a first offending debut, every smaller prime has a second run.
This is independent of either quantitative estimate. -/
lemma simultaneous {a : ℕ → ℕ} (ha : IsLexEarliest a) {n p d : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (he : a n = d*p) (hf : ∀ i, 1 ≤ i → i < n → ¬p ∣ a i)
    (hd : 3 ≤ d)
    (earlier : ∀ j, j < n → ∀ q : ℕ, 2 ≤ j → q.Prime → q ∣ a j →
      (∀ i, 1 ≤ i → i < j → ¬q ∣ a i) → a j ≤ 2*q)
    {q : ℕ} (hq : q.Prime) (hqp : q < p) :
    ∃ j t, 2 ≤ j ∧ j+1 < t ∧ t < n ∧ d*q ∣ a t ∧
      ((a j = q ∧ a (j+1) = 2*q) ∨ (a j = 2*q ∧ a (j+1) = q)) := by
  obtain ⟨t, ht, htn, hdq⟩ := shadow ha hn hp he hf hq hqp
  have hqt := dvd_trans (Nat.dvd_mul_left q d) hdq
  obtain ⟨j, hj, hjt, hqj, fresh⟩ := first_index ha hq ht hqt
  have le := earlier j (by omega) q hj hq hqj fresh
  have hv := lex_valid ha
  have pair : (a j = q ∧ a (j+1) = 2*q) ∨ (a j = 2*q ∧ a (j+1) = q) := by
    rcases birth ha (by omega : 1 ≤ j) hq hqj fresh with h|⟨hne,hnxt⟩
    · exact Or.inl h
    · have eq : a j = 2*q := by
        by_contra ne
        have := multiple_ge_three hqj (hv.1 j (by omega)) hne ne
        have := hq.pos
        omega
      exact Or.inr ⟨eq,hnxt⟩
  have gt : 2*q < a t :=
    (Nat.mul_lt_mul_of_pos_right (show 2 < d by omega) hq.pos).trans_le
      (Nat.le_of_dvd (hv.1 t ht) hdq)
  refine ⟨j, t, hj, ?_, htn, hdq, pair⟩
  by_contra! h
  rcases (show t = j ∨ t = j+1 by omega) with rfl|rfl
  · omega
  · rcases pair with h|h <;> omega

/-- A prime need not be new here. Only the start of its current run matters.
The comparison is strict because the unused prime P is below twice q. -/
lemma early_return {a : ℕ → ℕ} (ha : IsLexEarliest a) {i q P c : ℕ}
    (hi : 2 ≤ i) (hp : P.Prime) (hq : q.Prime) (hg : P < 2*q)
    (hm : ∀ j, 1 ≤ j → j < i → ¬ P ∣ a j)
    (hn : ¬ q ∣ a (i-1)) (he : a i = c*q) : c ∣ a (i-1) := by
  have hv := lex_valid ha
  have hc : 0 < c := by
    have h := hv.1 i (by omega)
    rw [he] at h
    exact Nat.pos_of_dvd_of_pos (dvd_mul_right c q) h
  let g := Nat.gcd c (a (i-1))
  have gc : g ∣ c := Nat.gcd_dvd_left _ _
  have gp := Nat.pos_of_dvd_of_pos gc hc
  have hle : a i ≤ g*P := by
    apply greedy ha (by omega) (Nat.mul_pos gp hp.pos)
    · intro j hj hji eq
      exact hm j hj hji (eq.symm ▸ Nat.dvd_mul_left P g)
    · intro _ r hr hprev
      have hrp : ¬ r ∣ P := by
        rw [Nat.prime_dvd_prime_iff_eq hr hp]
        rintro rfl
        exact hm (i-1) (by omega) (by omega) hprev
      have hrq : ¬ r ∣ q := by
        rw [Nat.prime_dvd_prime_iff_eq hr hq]
        rintro rfl
        exact hn hprev
      rw [he, hr.dvd_mul, hr.dvd_mul, or_iff_left hrp, or_iff_left hrq]
      exact ⟨fun h => dvd_trans h gc, fun h => Nat.dvd_gcd h hprev⟩
  rw [he] at hle
  have lt := hle.trans_lt (Nat.mul_lt_mul_of_pos_left hg gp)
  rw [← Nat.mul_assoc] at lt
  have lt' := Nat.lt_of_mul_lt_mul_right lt
  obtain ⟨u, hu⟩ := gc
  have u2 : u < 2 := Nat.lt_of_mul_lt_mul_left (hu ▸ lt' : g*u < g*2)
  have u1 : u = 1 := by
    by_contra! h
    rw [show u = 0 by omega, mul_zero] at hu
    omega
  rw [hu, u1, mul_one]
  exact Nat.gcd_dvd_right _ _

/-- A third or later occurrence of q before P appears forces the row 3*q
to have been reached by at most one position later. This includes the case
in which the observed term is itself the right member of a pair. -/
lemma triple_by_return {a : ℕ → ℕ} (ha : IsLexEarliest a) {q P j t : ℕ}
    (hp : P.Prime) (hq : q.Prime) (hg : P < 2*q)
    (hm : ∀ s, 1 ≤ s → s ≤ t → ¬ P ∣ a s)
    (hj : 2 ≤ j) (pair : (a j = q ∧ a (j+1) = 2*q) ∨ (a j = 2*q ∧ a (j+1) = q))
    (hjt : j+1 < t) (hqt : q ∣ a t) :
    ∃ k, 1 ≤ k ∧ k ≤ t+1 ∧ 3*q ∣ a k := by
  have hv := lex_valid ha
  have first : q ∣ a j ∧ q ∣ a (j+1) := by
    rcases pair with ⟨h,e⟩|⟨h,e⟩ <;> rw [h,e] <;> simp
  have gap : t ≠ j+2 := by
    rintro rfl
    exact (run hv (by omega : 1 ≤ j+1) hq first.2).mp hqt ⟨by omega, first.1⟩
  obtain ⟨i, hji, hit, hqi, hn⟩ :
      ∃ i, j+1 < i ∧ i ≤ t ∧ q ∣ a i ∧ ¬q ∣ a (i-1) := by
    by_cases h : q ∣ a (t-1)
    · refine ⟨t-1, by omega, by omega, h, fun hd => ?_⟩
      have next : q ∣ a (t-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]
      exact (run hv (by omega : 1 ≤ t-1) hq h).mp next ⟨by omega, hd⟩
    · exact ⟨t, hjt, le_rfl, hqt, h⟩
  have follow := (run hv (by omega : 1 ≤ i) hq hqi).mpr fun h => hn h.2
  obtain ⟨c, he⟩ := hqi
  rw [Nat.mul_comm] at he
  have prev := early_return ha (by omega : 2 ≤ i) hp hq hg
    (fun s hs hsi => hm s hs (by omega)) hn he
  by_contra! no
  have hc : ¬ 3 ∣ c := by
    intro h
    apply no i (by omega) (by omega)
    rw [he]
    exact mul_dvd_mul h (dvd_refl q)
  have le : a (i+1) ≤ 3*q := by
    apply greedy ha (by omega) (Nat.mul_pos (by decide) hq.pos)
    · intro s hs hsi e
      apply no s hs (by omega)
      rw [e]
    · intro _ r hr hri
      rw [Nat.add_sub_cancel] at hri
      have splitd := hri
      rw [he, hr.dvd_mul] at splitd
      rcases splitd with hrc | hrq
      · have hprev := dvd_trans hrc prev
        have hr3 : ¬r ∣ 3 := by
          rw [Nat.prime_dvd_prime_iff_eq hr Nat.prime_three]
          rintro rfl
          exact hc hrc
        have hrq : ¬r ∣ q := by
          rw [Nat.prime_dvd_prime_iff_eq hr hq]
          rintro rfl
          exact hn hprev
        exact iff_of_false (mt hr.dvd_mul.mp (not_or.mpr ⟨hr3,hrq⟩))
          (fun h => (run hv (by omega : 1 ≤ i) hr hri).mp h ⟨by omega,hprev⟩)
      · have eq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
        subst r
        exact iff_of_true (Nat.dvd_mul_left q 3) follow
  have ne₁ : a (i+1) ≠ a j := fun e => by
    have := hv.2.1 (i+1) j (by omega) (by omega) e
    omega
  have ne₂ : a (i+1) ≠ a (j+1) := fun e => by
    have := hv.2.1 (i+1) (j+1) (by omega) (by omega) e
    omega
  have ge : 3*q ≤ a (i+1) := by
    apply multiple_ge_three follow (hv.1 _ (by omega)) <;> rcases pair with h|h <;> omega
  apply no (i+1) (by omega) (by omega)
  rw [le_antisymm le ge]

/-- The predecessor of a prime p greater than two is larger than p/2. -/
lemma preceding_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ q, Nat.Prime q ∧ q < p ∧ p < 2*q ∧ ∀ r, Nat.Prime r → r < p → r ≤ q := by
  let q := Nat.findGreatest Nat.Prime (p-1)
  have hq : q.Prime := Nat.findGreatest_spec (by omega : 2 ≤ p-1) Nat.prime_two
  have hqp : q < p := Nat.lt_of_le_of_lt (Nat.findGreatest_le (p-1)) (by omega)
  have upper (r : ℕ) (hr : r.Prime) (hlt : r < p) : r ≤ q :=
    Nat.le_findGreatest (by omega : r ≤ p-1) hr
  obtain ⟨r, hr, hqr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have hrp : p ≤ r := le_of_not_gt (fun h => hqr.not_ge (upper r hr h))
  have ne : p ≠ 2*q := by
    intro eq
    have hd : q ∣ p := by rw [eq]; exact Nat.dvd_mul_left q 2
    exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  exact ⟨q, hq, hqp, by omega, upper⟩

/-- Under the two order assumptions no prime can have an irregular debut.
A first failure gives an earlier return of its immediate predecessor q.
The triple from this return would require an even larger prime before p. -/
lemma ordered_birth {a : ℕ → ℕ} (ha : IsLexEarliest a) (h₁ : H1) (h₂ : H2)
    (n : ℕ) : ∀ p : ℕ, 2 ≤ n → p.Prime → p ∣ a n →
      (∀ i, 1 ≤ i → i < n → ¬p ∣ a i) → a n ≤ 2*p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn hp hd hf
    by_contra! bad
    obtain ⟨d, he⟩ := hd
    rw [mul_comm] at he
    rw [he] at bad
    have hd3 : 3 ≤ d := Nat.lt_of_mul_lt_mul_right bad
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hrp := before ha hp hf hr (by omega : 1 ≤ n-1) (by omega)
      (dvd_trans hrd (cofactor ha hn hp he hf))
    obtain ⟨q, hq, hqp, hg, top⟩ := preceding_prime hp (hr.two_le.trans_lt hrp)
    obtain ⟨j, t, hj, hjt, htn, hdq, pair⟩ := simultaneous ha hn hp he hf hd3 ih hq hqp
    obtain ⟨k, hk, hkt, h3⟩ := triple_by_return ha hp hq hg
      (fun s hs hst => hf s hs (by omega : s < n)) hj pair hjt
      (dvd_trans (Nat.dvd_mul_left q d) hdq)
    obtain ⟨u, hu, huk, eu⟩ := h₁ a ha q k hq hk h3
    obtain ⟨v, hv, hvu, hpv, hqv⟩ := h₂ a ha q u hq hu eu
    exact hqv.not_ge (top _ hpv (before ha hp hf hpv hv (by omega : v < n) (dvd_refl _)))

-- Final use of the first-pair dichotomy adapted from HoganV:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5762e32979fd9657fb7750c226ec6d1707bec998/reductions/oeis-a280745.R1.H2.R1.lean#L471-L481
theorem main : H1 → H2 → OMA.R_oeis_a280745_R1.H2 := by
  intro h₁ h₂ a ha k hk hp hc
  obtain ⟨n, hn, hnk, hd, hf⟩ := first_index ha hp (by omega : 1 ≤ k) (dvd_refl _)
  rcases birth ha (by omega : 1 ≤ n) hp hd hf with ⟨eq,hnext⟩|⟨_,eq⟩
  · have h := (lex_valid ha).2.1 n k (by omega) (by omega) eq
    subst n
    exfalso
    apply hp.coprime_iff_not_dvd.mp hc
    rw [hnext]
    exact Nat.dvd_mul_left _ _
  · have h := (lex_valid ha).2.1 (n+1) k (by omega) (by omega) eq
    rw [show k-1 = n by omega]
    exact ordered_birth ha h₁ h₂ n (a k) hn hp hd hf

end OMA.R_oeis_a280745_R1_H2_R2
